From Stdlib Require Import Utf8.
Set Warnings "-ambiguous-paths,-notation-overridden,-notation-incompatible-format".
From mathcomp Require Import boot order algebra fingroup solvable.cyclic distr reals.
From extructures Require Import ord fmap.
From SSProve Require Import NominalPrelude.
From SSProve.Crypt Require Import Schnorr Axioms SubDistr Casts
  UniformDistrLemmas UniformStateProb.
From SSProve.Crypt.nominal Require Import Pr.
From Rewinding.Reflection Require Import HeapState Fork CheckpointBounds.

Import PackageNotation pkg_heap GRing.Theory Num.Theory Order.Theory.
Local Open Scope package_scope.
Local Open Scope ring_scope.
Set SsrOldRewriteGoalsOrder.

Module InteractiveSchnorr (GP : Schnorr.GroupParam).
Module Protocol := Schnorr.Schnorr GP.
Import Protocol.MyAlg.

Local Definition challenges := uniform #|Protocol.MyParam.Challenge|.

Definition verify h a e z : bool := otf (Verify h a e z).
Definition witness_for h w : bool := Protocol.MyParam.R (otf h) (otf w).

Definition commit_op := mkopsig 1 choiceStatement choiceMessage.
Definition respond_op := mkopsig 2 choiceChallenge choiceResponse.
Definition prover_interface : Interface := mkfmap [:: commit_op; respond_op].
Notation prover := (package [interface] prover_interface).

Definition acceptance_game h : raw_code chBool :=
  a ← op commit_op ⋅ h ;;
  e ← sample challenges ;;
  z ← op respond_op ⋅ e ;;
  ret (verify h a e z).

Local Definition success_at (c : raw_code chBool) h :=
  \P_[Pr_code c h] (fun result => fst result).

Definition acceptance_probability (P : prover) h :=
  success_at (code_link (acceptance_game h) P) empty_heap.

Definition honest_round h w : raw_code chBool :=
  a ← Commit h w ;;
  e ← sample challenges ;;
  z ← Response h w a e ;;
  ret (verify h a e z).

Fixpoint honest_repetition (rounds : nat) h w : raw_code chBool :=
  match rounds with
  | 0%N => ret true
  | rounds'.+1 =>
      accepted ← honest_round h w ;;
      if accepted then honest_repetition rounds' h w else ret false
  end.

Definition honest_acceptance h w := success_at (honest_round h w) empty_heap.

Definition repetition_acceptance rounds h w :=
  success_at (honest_repetition rounds h w) empty_heap.

Local Definition response_type := chProd choiceChallenge choiceResponse.
Local Definition commit (P : prover) h := resolve P commit_op h.
Local Definition respond (P : prover) e := resolve P respond_op e.

Local Definition trial (P : prover) : raw_code response_type :=
  e ← sample challenges ;;
  z ← respond P e ;;
  ret (e, z).

Local Definition accept_response h a (r : response_type) :=
  verify h a (fst r) (snd r).

Local Definition good_pair h a (first second : response_type) :=
  [&& fst first != fst second, accept_response h a first & accept_response h a second].

Local Definition extract_from_pair h a (first second : response_type) :=
  if good_pair h a first second then
    Extractor h a (fst first) (fst second) (snd first) (snd second)
  else None.

Local Definition fork_address := 0%N.

Definition extract (P : prover) h : raw_code (chOption choiceWitness) :=
  '(a, (first, second)) ← fork_after fork_address (commit P h) (fun _ => trial P)
    (fun _ => trial P) empty_heap ;;
  ret (extract_from_pair h a first second).

Local Definition valid_witness h (w : chOption choiceWitness) :=
  if w is Some x then witness_for h x else false.

Definition extraction_probability (P : prover) h :=
  \P_[Pr_code (extract P h) empty_heap] (fun result => valid_witness h (fst result)).

Local Lemma has_commit : fhas prover_interface commit_op.
Proof. by rewrite /prover_interface /fhas /= !setmE. Qed.

Local Lemma has_respond : fhas prover_interface respond_op.
Proof. by rewrite /prover_interface /fhas /= !setmE. Qed.

Lemma acceptance_game_valid h : ValidCode emptym prover_interface (acceptance_game h).
Proof.
apply: valid_opr; first exact: has_commit.
move=> a; apply: valid_sampler => e.
apply: valid_opr; first exact: has_respond.
by move=> z; apply: valid_ret.
Qed.

Local Lemma trial_valid P : ValidCode (locs P) [interface] (trial P).
Proof.
apply: valid_sampler => e.
refine (@valid_bind (locs P) [interface] _ _ _ _ _ _).
- exact (@valid_resolve _ _ _ _ _ _ (pack_valid P) has_respond).
- by move=> z; apply: valid_ret.
Qed.

Lemma extract_valid P h : ValidCode (heap_locations fork_address) [interface] (extract P h).
Proof.
have commit_valid : ValidCode (locs P) [interface] (commit P h) :=
  @valid_resolve _ _ _ _ _ _ (pack_valid P) has_commit.
unfold extract.
refine (@valid_bind (heap_locations fork_address) [interface] _ _ _ _ _ _).
- exact (@fork_after_valid _ _ _ _ _ _ _ _ _ _ commit_valid
    (fun _ => trial_valid P) (fun _ => trial_valid P)).
- by case=> a [first second]; apply: valid_ret.
Qed.

Local Definition soundness_input :=
  chProd choiceStatement (chProd choiceMessage (chProd response_type response_type)).
Local Definition soundness_op := mkopsig Protocol.Sigma.SOUNDNESS soundness_input chBool.
Local Definition soundness_interface : Interface := mkfmap [:: soundness_op].

Local Definition test_pair (input : soundness_input) : raw_package :=
  mkfmap [:: (0%N, mkdef chUnit chBool
    (fun _ => opr soundness_op input (@ret chBool)))].

Local Lemma test_pair_valid input :
  ValidPackage emptym soundness_interface A_export (test_pair input).
Proof.
rewrite /test_pair /A_export /RUN.
apply: valid_package_cons.
move=> []; apply: valid_opr; first exact: fhas_set.
by move=> result; apply: valid_ret.
Qed.

Local Lemma resolve_test_pair game input :
  resolve (link (test_pair input) game) RUN tt = resolve game soundness_op input.
Proof.
rewrite resolve_link /test_pair /RUN /= resolve_set eqxx coerce_kleisliE.
change ((result ← resolve game soundness_op input ;; ret result) =
  resolve game soundness_op input).
exact: bind_ret.
Qed.

Local Lemma test_pair_probability game input :
  Pr (link (test_pair input) game) true =
  Pr_fst (resolve game soundness_op input) true.
Proof. by rewrite Pr_Pr_fst resolve_test_pair. Qed.

Local Lemma soundness_true h a first second :
  resolve Protocol.Sigma.Special_Soundness_t soundness_op (h, (a, (first, second))) =
  ret (good_pair h a first second).
Proof.
rewrite /Protocol.Sigma.Special_Soundness_t /= resolve_set eqxx coerce_kleisliE.
by case: first second => [e z] [e' z'].
Qed.

Local Lemma soundness_extract h a first second :
  resolve Protocol.Sigma.Special_Soundness_f soundness_op (h, (a, (first, second))) =
  ret (valid_witness h (extract_from_pair h a first second)).
Proof.
rewrite /Protocol.Sigma.Special_Soundness_f /= resolve_set eqxx coerce_kleisliE.
case: first second => [e z] [e' z'].
by rewrite /extract_from_pair /good_pair /accept_response /verify /=;
  case: ([&& e != e', otf (Verify h a e z) & otf (Verify h a e' z')]).
Qed.

(** A pair of accepted responses to distinct challenges yields a witness. *)
Lemma schnorr_special_soundness h a first second :
  good_pair h a first second ->
  valid_witness h (extract_from_pair h a first second).
Proof.
move=> accepted.
pose input : soundness_input := (h, (a, (first, second))).
have eq := Protocol.extractor_success emptym (test_pair input) (test_pair_valid input).
rewrite /Protocol.Sigma.ɛ_soundness /AdvantageE
  (test_pair_probability Protocol.Sigma.Special_Soundness_t input)
  (test_pair_probability Protocol.Sigma.Special_Soundness_f input) in eq.
rewrite /input (soundness_true h a first second) (soundness_extract h a first second)
  !Pr_fst_ret !dunit1E accepted in eq.
move/eqP: eq. rewrite normr_eq0 subr_eq0.
by case: (valid_witness h (extract_from_pair h a first second)); rewrite ?oner_eq0.
Qed.

Local Definition checkpoint_type : choiceType :=
  prod_choiceType choiceMessage (chMap chNat chNat).

Local Definition trial_result : choiceType :=
  prod_choiceType response_type (chMap chNat chNat).

Local Definition checkpoints (P : prover) h : distr R checkpoint_type :=
  Pr_code (commit P h) empty_heap.

Local Definition trials (P : prover) (state : checkpoint_type) : distr R trial_result :=
  Pr_code (trial P) (snd state).

Local Definition trial_accepts h (state : checkpoint_type) (result : trial_result) :=
  accept_response h (fst state) (fst result).

Local Definition trial_challenge (result : trial_result) := fst (fst result).

Local Lemma uniform_point {n} (i : 'I_n) :
  (uniform n).π2 i = (n%:R)^-1 :> R.
Proof.
have card : #|fin_family n| = n := card_ord n.
change (@UniformDistrLemmas.r (fin_family n) = (n%:R)^-1).
by rewrite /UniformDistrLemmas.r card mul1r.
Qed.

Local Lemma trial_challenge_mass P state (e : choiceChallenge) :
  \P_[trials P state] (fun t => (trial_challenge t == e)%B)
  <= (#|Protocol.MyParam.Challenge|%:R)^-1.
Proof.
rewrite /trials /trial Pr_code_sample pr_dlet -(uniform_point e) pr_pred1 pr_exp.
apply: le_exp.
- apply: bounded_has_exp; exists 1 => chosen.
  by rewrite ger0_norm; [apply: le1_pr | apply: ge0_pr].
- apply: bounded_has_exp; exists 1 => chosen.
  change (`| (((chosen == e)%B)%:R : R) | <= 1).
  by case: (chosen == e)%B; rewrite ?normr1 ?normr0 ?ler01.
- move=> chosen.
  rewrite Pr_code_bind pr_dlet.
  have -> : \E_[Pr_code (respond P chosen) (snd state)]
      (fun result => \P_[Pr_code (ret (chosen, fst result)) (snd result)]
        (fun t => (trial_challenge t == e)%B)) =
      \E_[Pr_code (respond P chosen) (snd state)] (fun _ => ((chosen == e)%B)%:R).
    by apply: eq_exp => [[z h]] _; rewrite Pr_code_ret pr_dunit.
  rewrite exp_cst.
  change (\P_[Pr_code (respond P chosen) (snd state)] predT *
      (((chosen == e)%B)%:R : R) <= ((chosen == e)%B)%:R).
  case: (chosen == e)%B; last by rewrite mulr0.
  by rewrite mulr1; apply: le1_pr.
Qed.

Local Lemma acceptance_probabilityE P h :
  acceptance_probability P h =
  \E_[checkpoints P h] (fun state => \P_[trials P state] (trial_accepts h state)).
Proof.
rewrite /acceptance_probability /success_at /acceptance_game; cbn [code_link].
rewrite Pr_code_bind pr_dlet.
apply: eq_exp => [[a mem]] _.
rewrite /trials /trial !Pr_code_sample !pr_dlet.
apply: eq_exp => e _.
rewrite !Pr_code_bind !pr_dlet.
by apply: eq_exp => [[z mem']] _; rewrite !Pr_code_ret !pr_dunit.
Qed.

Local Lemma witness_check h a first second :
  valid_witness h (extract_from_pair h a first second) = good_pair h a first second.
Proof.
case accepted: (good_pair h a first second).
- have good : good_pair h a first second by rewrite accepted.
  exact: (schnorr_special_soundness h a first second good).
- by rewrite /extract_from_pair accepted.
Qed.

Local Lemma extraction_probabilityE P h :
  extraction_probability P h =
  \E_[checkpoints P h] (fun state =>
    \E_[trials P state] (fun first =>
      \P_[trials P state] (fun second =>
        [&& trial_accepts h state first, trial_accepts h state second &
            trial_challenge first != trial_challenge second]))).
Proof.
rewrite /extraction_probability /extract Pr_code_bind fork_after_sound
  (dlet_dlet_ext (t := checkpoints P h)) pr_dlet.
apply: eq_exp => [[a mem]] _.
rewrite (dlet_dlet_ext (t := trials P (a, mem))) pr_dlet.
apply: eq_exp => first _.
rewrite (dlet_dlet_ext (t := trials P (a, mem))) pr_dlet [in RHS]pr_exp.
apply: eq_exp => second _.
rewrite dlet_unit_ext; case: first second => [[e z] mem1] [[e' z'] mem2].
rewrite Pr_code_ret pr_dunit /= witness_check /good_pair /trial_accepts
  /trial_challenge /accept_response /=.
by case: (verify h a e z); case: (verify h a e' z'); case: (e == e')%B.
Qed.

(** The prover gets one public statement and the verifier's uniform challenge.
    The extractor returns a witness for the same statement. *)
Theorem schnorr_proof_of_knowledge P h :
  let eps := acceptance_probability P h in
  eps^2 - eps / (#|Protocol.MyParam.Challenge|%:R) <= extraction_probability P h.
Proof.
rewrite /= acceptance_probabilityE extraction_probabilityE
  (mulrC (\E_[checkpoints P h]
     (fun state => \P_[trials P state] (trial_accepts h state)))).
apply: distinct_challenge_bound.
- by rewrite invr_ge0 ler0n.
- exact: trial_challenge_mass.
Qed.

Local Lemma group_order_positive : (0 < Protocol.q)%N.
Proof. exact: prime_gt0 GP.prime_order. Qed.

Local Lemma witness_count : #|Protocol.MyParam.Witness| = Protocol.q.
Proof. by rewrite /Protocol.MyParam.Witness card_ord Protocol.order_ge1. Qed.

Local Lemma challenge_count : #|Protocol.MyParam.Challenge| = Protocol.q.
Proof. exact: witness_count. Qed.

Local Lemma uniform_expect_one n :
  (0 < n)%N -> \E_[(uniform n).π2] (fun _ => 1) = 1.
Proof.
move=> n_pos.
rewrite exp_cst mulr1 pr_predT.
exact: (@is_lossless_op (uniform n) (@LosslessOp_uniform n n_pos)).
Qed.

Local Lemma honest_verifies h w (nonce : choiceWitness) (e : choiceChallenge) :
  witness_for h w ->
  verify h (fto (GP.g ^+ (otf nonce))%g) e
    (fto ((otf nonce + otf e * otf w)%R)).
Proof.
rewrite /witness_for /Protocol.MyParam.R => /eqP key.
rewrite /verify /Verify !otf_fto key.
rewrite expgD_Zp ?dvdnn ?group_order_positive //.
rewrite -expgM.
apply/eqP; congr (_ * _)%g.
change ((GP.g ^+ ((otf e * otf w) %% (Zp_trunc Protocol.q).+2)%N)%g =
  (GP.g ^+ (otf w * otf e)%N)%g).
have -> : ((otf e * otf w) %% (Zp_trunc Protocol.q).+2)%N =
    ((otf e * otf w) %% Protocol.q)%N.
  exact: (congr1 (fun d => ((otf e * otf w) %% d)%N) Protocol.order_ge1).
by rewrite /Protocol.q expg_mod_order mulnC.
Qed.

Local Lemma honest_round_continuation h w mem (next : raw_code chBool) :
  witness_for h w ->
  (forall h', success_at next h' = 1) ->
  success_at (accepted ← honest_round h w ;; if accepted then next else ret false) mem = 1.
Proof.
move=> key continuation.
rewrite /success_at /honest_round /Commit /Response.
cbn [prog bind].
rewrite Pr_code_sample pr_dlet -[RHS](uniform_expect_one i_witness).
  apply: eq_exp => nonce _.
  rewrite Pr_code_put Pr_code_sample pr_dlet
    -[RHS](uniform_expect_one #|Protocol.MyParam.Challenge|).
    apply: eq_exp => e _.
    rewrite Pr_code_get get_set_heap_eq (honest_verifies h w nonce e key).
    exact: continuation.
  rewrite challenge_count; exact: group_order_positive.
rewrite /i_witness witness_count; exact: group_order_positive.
Qed.

Theorem schnorr_iterated_completeness rounds h w :
  witness_for h w -> repetition_acceptance rounds h w = 1.
Proof.
move=> key; rewrite /repetition_acceptance.
have complete_at n mem : success_at (honest_repetition n h w) mem = 1.
  elim: n mem => [mem|n IH mem] /=.
  - by rewrite /success_at Pr_code_ret pr_dunit.
  - exact: honest_round_continuation key IH.
exact: complete_at.
Qed.

Theorem schnorr_completeness h w :
  witness_for h w -> honest_acceptance h w = 1.
Proof.
move=> key.
have complete := schnorr_iterated_completeness 1 h w key.
change (success_at
  (accepted ← honest_round h w ;; if accepted then @ret chBool true else ret false)
  empty_heap = 1) in complete.
have H : (fun b : bool => if b then @ret chBool true else ret false) = @ret chBool.
  by apply: boolp.funext; case.
by rewrite H bind_ret in complete.
Qed.

End InteractiveSchnorr.
