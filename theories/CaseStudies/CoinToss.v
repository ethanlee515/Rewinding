From Stdlib Require Import Utf8.
Set Warnings "-ambiguous-paths,-notation-overridden,-notation-incompatible-format".
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype choice ssrnat seq fintype
  bigop order algebra distr reals realsum arithmetic_tactic.
From extructures Require Import ord fmap.
From SSProve Require Import NominalPrelude.
From SSProve.Crypt.nominal Require Import Pr.
From SSProve.Crypt Require Import Axioms SubDistr Casts.
From Rewinding.Reflection Require Import HeapState Fork CheckpointBounds.

Import PackageNotation pkg_heap GRing.Theory Num.Theory Order.Theory.
Local Open Scope package_scope.
Local Open Scope ring_scope.
Set SsrOldRewriteGoalsOrder.

Section CoinToss.

Context {PublicParameter Commitment Opening : choice_type}.
Variable setup : distr R PublicParameter.
Variable verify : PublicParameter -> bool -> Commitment -> Opening -> bool.

Definition commit_op := mkopsig 1 PublicParameter Commitment.
Definition toss_op := mkopsig 2 chBool (chProd chBool Opening).
Definition bind_op :=
  mkopsig 3 PublicParameter (chProd Commitment (chProd Opening Opening)).

Definition committer_interface : Interface := mkfmap [:: commit_op; toss_op].
Definition binder_interface : Interface := mkfmap [:: bind_op].
Notation committer := (package [interface] committer_interface).
Notation binder := (package [interface] binder_interface).

Local Definition fair_bit : Op := (chBool; duni [:: false; true]).

(** The coin-toss game succeeds when the opening verifies and the xor is the
    target bit. Failure to return an opening contributes zero success. *)
Definition coin_toss_game (target : bool) : raw_code chBool :=
  p ← sample (PublicParameter; setup) ;;
  c ← op commit_op ⋅ p ;;
  challenge ← sample fair_bit ;;
  result ← op toss_op ⋅ challenge ;;
  let bit := fst result in
  let opening := snd result in
  ret (verify p bit c opening && (xorb bit challenge == target)).

(** The binder returns a single commitment and openings to false and true. *)
Definition binding_game : raw_code chBool :=
  p ← sample (PublicParameter; setup) ;;
  '(c, (opening_false, opening_true)) ← op bind_op ⋅ p ;;
  ret (verify p false c opening_false && verify p true c opening_true).

Local Definition singleton_package L I (o : opsig)
    (body : src o -> raw_code (tgt o))
    (valid : forall x, ValidCode L I (body x)) :
    package I (mkfmap [:: o]).
Proof.
case: o body valid => id [S T] body valid.
refine (mkpackage L (mkfmap [:: (id, mkdef S T body)]) _).
Defined.

Local Lemma resolve_singleton L I o body valid x :
  resolve (singleton_package L I o body valid) o x = body x.
Proof.
case: o body valid x => id [S T] body valid x.
rewrite /resolve /= setmE eqxx.
change (@coerce_kleisli S S T T body x = body x).
by rewrite coerce_kleisliE.
Qed.

Local Lemma has_commit : fhas committer_interface commit_op.
Proof. by rewrite /committer_interface /fhas /= !setmE. Qed.

Local Lemma has_toss : fhas committer_interface toss_op.
Proof. by rewrite /committer_interface /fhas /= !setmE. Qed.

Local Lemma has_bind : fhas binder_interface bind_op.
Proof. exact: fhas_set. Qed.

Local Lemma coin_toss_game_valid target :
  ValidCode emptym committer_interface (coin_toss_game target).
Proof.
apply: valid_sampler => p.
apply: valid_opr; first exact: has_commit.
move=> c; apply: valid_sampler => challenge.
apply: valid_opr; first exact: has_toss.
by case=> bit opening; apply: valid_ret.
Qed.

Local Lemma binding_game_valid : ValidCode emptym binder_interface binding_game.
Proof.
apply: valid_sampler => p.
apply: valid_opr; first exact: has_bind.
by case=> c [first_result second_result]; apply: valid_ret.
Qed.

Local Definition run_game {I} {game : raw_code chBool}
    (valid : ValidCode emptym I game) :=
  singleton_package emptym I RUN (fun _ => game) (fun _ => valid).

(** [Pr] runs the linked game from the standard empty heap. *)
Definition coin_toss_success (A : committer) target :=
  Pr (link (run_game (coin_toss_game_valid target)) A) true.

Definition binding_success (B : binder) :=
  Pr (link (run_game binding_game_valid) B) true.

Local Definition commit (A : committer) p := resolve A commit_op p.
Local Definition toss (A : committer) challenge := resolve A toss_op challenge.

(** A response of [bit] to this challenge produces [target]. *)
Local Definition opening_challenge target bit := xorb bit target.
Local Definition fork_address := 0%N.

Local Definition bind_code (A : committer) target p : raw_code (tgt bind_op) :=
  '(c, (first_result, second_result)) ←
    fork_after fork_address (commit A p)
      (fun _ => toss A (opening_challenge target false))
      (fun _ => toss A (opening_challenge target true)) empty_heap ;;
  ret (c, (snd first_result, snd second_result)).

Local Lemma bind_code_valid A target p :
  ValidCode (heap_locations fork_address) [interface] (bind_code A target p).
Proof.
have commit_valid : ValidCode (locs A) [interface] (commit A p) :=
  @valid_resolve _ _ _ _ _ _ (pack_valid A) has_commit.
have toss_valid challenge : ValidCode (locs A) [interface] (toss A challenge) :=
  @valid_resolve _ _ _ _ _ _ (pack_valid A) has_toss.
unfold bind_code.
refine (@valid_bind (heap_locations fork_address) [interface] _ _ _ _ _ _).
- exact (@fork_after_valid _ _ _ _ _ _ _ _ _ _ commit_valid
    (fun _ => toss_valid _) (fun _ => toss_valid _)).
- by case=> c [first_result second_result]; apply: valid_ret.
Qed.

Definition binding_adversary (A : committer) target : binder :=
  singleton_package (heap_locations fork_address) [interface] bind_op
    (bind_code A target) (bind_code_valid A target).

Local Lemma linked_game_probability I game (valid : ValidCode emptym I game)
    (p : package [interface] I) :
  Pr (link (run_game (game := game) valid) p) true =
  \P_[Pr_code (code_link game p) empty_heap] (fun result => fst result).
Proof.
rewrite Pr_Pr_fst /Pr_fst resolve_link /run_game resolve_singleton.
rewrite pr_pred1 pr_dmargin.
by apply: eq_pr => [[[] h]].
Qed.

Local Definition checkpoint : choiceType :=
  prod_choiceType (chProd PublicParameter Commitment) (chMap chNat chNat).

Local Definition checkpoints (A : committer) : distr R checkpoint :=
  \dlet_(p <- setup)
  \dlet_(z <- Pr_code (commit A p) empty_heap)
    dunit ((p, fst z), snd z).

Local Lemma checkpoint_bind (T : choiceType) A (next : checkpoint -> distr R T) :
  (\dlet_(p <- setup)
   \dlet_(z <- Pr_code (commit A p) empty_heap)
     next ((p, fst z), snd z)) = \dlet_(s <- checkpoints A) next s.
Proof.
rewrite /checkpoints (dlet_dlet_ext (t := setup)).
apply: eq_dlet => p.
rewrite (dlet_dlet_ext (t := Pr_code (commit A p) empty_heap)).
apply: eq_dlet => z.
by rewrite dlet_unit_ext.
Qed.

Local Definition toss_probability A (s : checkpoint) challenge
    (accept : PublicParameter -> Commitment -> chProd chBool Opening -> bool) :=
  let '((p, c), h) := s in
  \P_[Pr_code (toss A challenge) h] (fun z => accept p c (fst z)).

Local Definition wins_toss A target s challenge :=
  toss_probability A s challenge
    (fun p c z => verify p (fst z) c (snd z) && (xorb (fst z) challenge == target)).

Local Definition opens_to A target bit s :=
  toss_probability A s (opening_challenge target bit)
    (fun p c z => verify p bit c (snd z)).

Local Lemma pr_bounds (T : choiceType) (d : distr R T) (e : pred T) :
  0 <= \P_[d] e /\ \P_[d] e <= 1.
Proof. split; [exact: ge0_pr | exact: le1_pr]. Qed.

Local Lemma wins_toss_bounds A target s challenge :
  0 <= wins_toss A target s challenge /\ wins_toss A target s challenge <= 1.
Proof. case: s => [[p c] h]; exact: pr_bounds. Qed.

Local Lemma opens_to_bounds A target bit s :
  0 <= opens_to A target bit s /\ opens_to A target bit s <= 1.
Proof. case: s => [[p c] h]; exact: pr_bounds. Qed.

Local Lemma fair_bit_expectation (f : bool -> R) :
  \E_[fair_bit.π2] f = (f false + f true) / 2.
Proof.
rewrite /esp (sum_finseq (r := [:: false; true])); last by case.
- by rewrite !big_cons big_nil addr0 /fair_bit /= !duni1E /= !mul1r -mulrDl.
- by [].
Qed.

Local Definition coin_toss_after_commit A target (s : checkpoint) :=
  let '((p, c), h) := s in
  Pr_code
    (challenge ← sample fair_bit ;;
     result ← toss A challenge ;;
     let bit := fst result in
     let opening := snd result in
     ret (verify p bit c opening && (xorb bit challenge == target))) h.

Local Lemma coin_toss_successE A target :
  coin_toss_success A target =
  \E_[checkpoints A] (fun s => (wins_toss A target s false + wins_toss A target s true) / 2).
Proof.
have gameE :
    Pr_code (code_link (coin_toss_game target) A) empty_heap =
    \dlet_(s <- checkpoints A) coin_toss_after_commit A target s.
  rewrite /coin_toss_game; cbn [code_link].
  rewrite Pr_code_sample -checkpoint_bind.
  apply: eq_dlet => p; rewrite Pr_code_bind.
  by apply: eq_dlet => [[c h]].
rewrite /coin_toss_success linked_game_probability gameE pr_dlet.
apply: eq_exp => [[[p c] h]] _.
rewrite /coin_toss_after_commit Pr_code_sample pr_dlet fair_bit_expectation.
congr ((_ + _) / _).
all: rewrite /wins_toss /toss_probability Pr_code_bind pr_dlet [in RHS]pr_exp.
all: apply: eq_exp => [[[bit opening] h']] _.
all: by rewrite Pr_code_ret pr_dunit.
Qed.

Local Lemma independent_checks (X Y : choiceType) (dx : distr R X) (dy : distr R Y)
    (a : pred X) (b : pred Y) (h : X -> Y -> heap) :
  \P_[\dlet_(x <- dx) \dlet_(y <- dy) Pr_code (ret (a x && b y)) (h x y)]
    (fun z => fst z) =
  \P_[dx] a * \P_[dy] b.
Proof.
rewrite pr_dlet [RHS]mulrC (pr_exp dx a) -expZ.
apply: eq_exp => x _.
rewrite pr_dlet.
cbn [GRing.mull_fun].
case ax: (a x).
- rewrite mulr1 pr_exp.
  by apply: eq_exp => y _; rewrite Pr_code_ret pr_dunit ?ax.
- rewrite mulr0 -[RHS](exp0 dy).
  by apply: eq_exp => y _; rewrite Pr_code_ret pr_dunit ?ax.
Qed.

Local Definition binding_after_commit A target (s : checkpoint) :=
  let '((p, c), h) := s in
  \dlet_(first_result <- Pr_code (toss A (opening_challenge target false)) h)
  \dlet_(second_result <- Pr_code (toss A (opening_challenge target true)) h)
    Pr_code (ret (verify p false c (snd (fst first_result)) &&
                  verify p true c (snd (fst second_result))))
      (set_heap empty_heap (heap_location fork_address) (snd second_result)).

Local Lemma binding_successE A target :
  binding_success (binding_adversary A target) =
  \E_[checkpoints A] (fun s => opens_to A target false s * opens_to A target true s).
Proof.
have gameE :
    Pr_code (code_link binding_game (binding_adversary A target)) empty_heap =
    \dlet_(s <- checkpoints A) binding_after_commit A target s.
  rewrite /binding_game; cbn [code_link].
  rewrite Pr_code_sample -checkpoint_bind.
  apply: eq_dlet => p.
  rewrite /binding_adversary resolve_singleton /bind_code bind_assoc.
  rewrite Pr_code_bind fork_after_sound
    (dlet_dlet_ext (t := Pr_code (commit A p) empty_heap)).
  apply: eq_dlet => [[c h]].
  rewrite /binding_after_commit.
  rewrite (dlet_dlet_ext (t := Pr_code (toss A (opening_challenge target false)) h)).
  apply: eq_dlet => first_result.
  rewrite (dlet_dlet_ext (t := Pr_code (toss A (opening_challenge target true)) h)).
  apply: eq_dlet => second_result.
  by case: first_result second_result => [[bit0 opening0] h0] [[bit1 opening1] h1];
    rewrite dlet_unit_ext.
rewrite /binding_success linked_game_probability gameE pr_dlet.
apply: eq_exp => [[[p c] h]] _.
exact: independent_checks.
Qed.

Local Lemma wins_opening A target bit s :
  wins_toss A target s (opening_challenge target bit) <= opens_to A target bit s.
Proof.
case: s => [[p c] h].
apply: subset_pr => [[[claimed opening] h']].
change (is_true (verify p claimed c opening && (xorb claimed (xorb bit target) == target)) ->
  is_true (verify p bit c opening)).
by case: target; case: bit; case: claimed => /=; rewrite ?andbT ?andbF.
Qed.

Local Lemma wins_toss_sum A target s :
  wins_toss A target s false + wins_toss A target s true =
  wins_toss A target s (opening_challenge target false) +
  wins_toss A target s (opening_challenge target true).
Proof. by rewrite /opening_challenge; case: target => //=; rewrite addrC. Qed.

Local Lemma bounded_expectation {X : choiceType} (d : distr R X) f :
  (forall x, 0 <= f x /\ f x <= 1) -> \E?_[d] f.
Proof.
move=> bounds; apply: bounded_has_exp; exists 1 => x.
by have [lo hi] := bounds x; rewrite ger0_norm.
Qed.

(** A malicious committer's chance of producing [target] is bounded by the
    success of the binder constructed from that committer. *)
Theorem coin_toss_security (A : committer) target :
  coin_toss_success A target <= (1 + binding_success (binding_adversary A target)) / 2.
Proof.
rewrite coin_toss_successE binding_successE.
pose d := checkpoints A.
pose a := opens_to A target false.
pose b := opens_to A target true.
have a_bounds s : 0 <= a s /\ a s <= 1 := opens_to_bounds A target false s.
have b_bounds s : 0 <= b s /\ b s <= 1 := opens_to_bounds A target true s.
have average_bound :
    \E_[d] (fun s => (wins_toss A target s false + wins_toss A target s true) / 2)
    <= \E_[d] (fun s => (a s + b s) / 2).
  apply: le_exp.
  - apply: bounded_expectation => s.
    have [? ?] := wins_toss_bounds A target s false.
    have [? ?] := wins_toss_bounds A target s true.
    split; lra.
  - apply: bounded_expectation => s.
    have [? ?] := a_bounds s; have [? ?] := b_bounds s.
    split; lra.
  - move=> s.
    rewrite wins_toss_sum.
    have first_opening := wins_opening A target false s.
    have second_opening := wins_opening A target true s.
    fold a in first_opening.
    fold b in second_opening.
    lra.
have sum_bound := two_openings d a b a_bounds b_bounds.
have averageE : \E_[d] (fun s => (a s + b s) / 2) =
    2^-1 * \E_[d] (fun s => a s + b s).
  rewrite -expZ.
  by apply: eq_exp => s _; rewrite /= mulrC.
rewrite averageE (expect_add_pos d a b (fun s => proj1 (a_bounds s))
  (fun s => proj1 (b_bounds s)) (bounded_expectation d a a_bounds)
  (bounded_expectation d b b_bounds)) in average_bound.
fold d a b.
apply: (le_trans average_bound).
rewrite (mulrC (1 + \E_[d] (fun s => a s * b s))).
apply: ler_wpM2l; last exact: sum_bound.
by rewrite invr_ge0 ler0n.
Qed.

(** If every binder succeeds with probability at most [epsilon], then the
    probability of producing any fixed target bit is at most [(1 + epsilon)/2]. *)
Corollary coin_toss_from_binding (epsilon : R)
    (binding : forall B, binding_success B <= epsilon) (A : committer) target :
  coin_toss_success A target <= (1 + epsilon) / 2.
Proof.
have := coin_toss_security A target.
have := binding (binding_adversary A target).
lra.
Qed.

End CoinToss.
