From Stdlib Require Import Utf8.
Set Warnings "-ambiguous-paths,-notation-overridden,-notation-incompatible-format".
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype choice ssrnat seq fintype
  bigop order algebra fingroup finalg zmodp distr reals realsum arithmetic_tactic.
From extructures Require Import ord fmap.
From SSProve Require Import NominalPrelude.
From SSProve.Crypt Require Import Axioms Casts.
From SSProve.Crypt.nominal Require Import Pr.
From Rewinding.Reflection Require Import HeapState Fork Retry CheckpointBounds.

Import PackageNotation pkg_heap GRing.Theory Num.Theory Order.Theory.
Local Open Scope package_scope.
Local Open Scope ring_scope.
Set SsrOldRewriteGoalsOrder.

Section FiatShamir.

Variable modulus_offset : nat.
Local Notation modulus := modulus_offset.+2.
Local Notation Z := 'Z_modulus.
Definition residue := chFin modulus.

Definition witness_for (s w : residue) : bool :=
  (s == (w : Z) ^+ 2) && ((s : Z) \is a GRing.unit).

Definition verify (s a : residue) (b : bool) (z : residue) : bool :=
  [&& (a : Z) \is a GRing.unit, (s : Z) \is a GRing.unit &
    (a : Z) * (if b then s else 1) == (z : Z) ^+ 2].

Local Definition units := enum [pred r : Z | r \is a GRing.unit].
Local Definition nonce : Op := (residue; duni units).
Local Definition bit : Op := (chBool; duni [:: false; true]).

Local Definition response (r w : residue) (b : bool) : residue :=
  (r : Z) * (if b then w else 1).

Definition honest_round (s w : residue) : raw_code chBool :=
  r ← sample nonce ;;
  b ← sample bit ;;
  ret (verify s ((r : Z) ^+ 2) b (response r w b)).

Local Lemma uniform_seq_weight (T : choiceType) (xs : seq T) :
  uniq xs -> (0 < size xs)%N -> dweight (duni xs : distr R T) = 1.
Proof.
move=> uniq_xs nonempty.
rewrite pr_predT (psum_finseq (r := xs)) //.
- rewrite (eq_big_seq (fun _ => ((size xs)%:R)^-1)).
  + rewrite big_const_seq count_predT iter_addr addr0.
    by rewrite -(mulr_natr ((size xs)%:R ^-1) (size xs)) mulrC divff // pnatr_eq0 -lt0n.
  + by move=> x hx; rewrite ger0_norm ?ge0_mu // duni1E undup_id // hx mul1r.
- move=> x; rewrite !inE duni1E.
  by case: (x \in xs); rewrite // mul0r eqxx.
Qed.

Local Lemma units_size : (0 < size units)%N.
Proof.
have : (1 : Z) \in units by rewrite /units mem_enum inE unitr1.
by case: units.
Qed.

Local Lemma nonce_weight : dweight nonce.π2 = 1.
Proof. by apply: uniform_seq_weight; rewrite ?enum_uniq ?units_size. Qed.

Local Lemma nonce_unit (r : residue) : r \in dinsupp nonce.π2 -> (r : Z) \is a GRing.unit.
Proof.
rewrite in_dinsupp /nonce /= duni1E /units mem_enum inE.
by case: (_ \is a GRing.unit); rewrite // mul0r eqxx.
Qed.

Local Lemma bit_expectation (f : bool -> R) :
  \E_[bit.π2] f = (f false + f true) / 2.
Proof.
rewrite /esp (sum_finseq (r := [:: false; true])); last by case.
- by rewrite !big_cons big_nil addr0 /bit /= !duni1E /= !mul1r -mulrDl.
- by [].
Qed.

Local Lemma bit_weight : dweight bit.π2 = 1.
Proof.
rewrite pr_exp bit_expectation /=.
change ((2 : R) / 2 = 1).
by rewrite divff // pnatr_eq0.
Qed.

Local Lemma half_complement : 1 - 1 / 2 = (1 / 2 : R).
Proof.
have halves : (1 / 2 : R) + 1 / 2 = 1.
  rewrite -mulrDl; change ((2 : R) / 2 = 1).
  by rewrite divff // pnatr_eq0.
by rewrite -{1}halves addrK.
Qed.

Local Lemma nonce_shift (w : Z) : w \is a GRing.unit ->
  dmargin (fun r => (r : Z) * w) nonce.π2 = nonce.π2.
Proof.
move=> Hw; apply: distr_ext => y.
rewrite dmargin_psumE (psum_finseq (r := [:: (y : Z) * w^-1])) ?big_seq1 //.
- rewrite mulrVK // eqxx mul1r /nonce /= !duni1E /units !mem_enum !inE.
  by rewrite unitrMl ?unitrV // ger0_norm ?mulr_ge0 ?invr_ge0 ?ler0n.
- move=> r; rewrite !inE mulf_eq0 pnatr_eq0 eqb0 negb_or negbK.
  move/andP=> [/eqP Hr _].
  by rewrite -Hr mulrK // eqxx.
Qed.

Local Lemma honest_verifies (s w r : residue) b :
  witness_for s w -> (r : Z) \is a GRing.unit -> verify s ((r : Z) ^+ 2) b (response r w b).
Proof.
move=> /andP [/eqP ->] unit_s unit_r.
rewrite /verify /response (unitrX _ unit_r) unit_s /=.
by case: b; rewrite ?mulr1 ?exprMn.
Qed.

Local Lemma honest_round_complete s w h :
  witness_for s w -> \P_[Pr_code (honest_round s w) h] (fun z => fst z) = 1.
Proof.
move=> Hw.
rewrite /honest_round Pr_code_sample pr_dlet -[RHS]nonce_weight pr_exp.
apply: eq_exp => r Hr.
rewrite Pr_code_sample pr_dlet bit_expectation !Pr_code_ret !pr_dunit.
rewrite (honest_verifies s w r false Hw (nonce_unit r Hr))
  (honest_verifies s w r true Hw (nonce_unit r Hr)) /=.
change ((2 : R) / 2 = 1).
by rewrite divff // pnatr_eq0.
Qed.

Theorem fiat_shamir_completeness s w :
  witness_for s w -> \P_[Pr_code (honest_round s w) empty_heap] (fun z => fst z) = 1.
Proof. exact: honest_round_complete. Qed.

Definition recover_witness (zero_response one_response : residue) : residue :=
  (one_response : Z) * (zero_response : Z)^-1.

Theorem fiat_shamir_special_soundness s a z0 z1 :
  verify s a false z0 -> verify s a true z1 -> witness_for s (recover_witness z0 z1).
Proof.
rewrite /verify mulr1.
move=> /and3P [unit_a unit_s /eqP Ha] /and3P [_ _ /eqP Hs].
have unit_z0 : (z0 : Z) \is a GRing.unit.
  by rewrite -(unitrX_pos (z0 : Z) (n := 2)) // -Ha.
have inv_square : ((z0 : Z)^-1) ^+ 2 = (a : Z)^-1.
  by rewrite Ha !expr2 invrM ?unit_z0.
by rewrite /witness_for /recover_witness exprMn inv_square -Hs mulrAC
  mulrV ?unit_a ?mul1r ?eqxx.
Qed.

Local Definition positive {T : choiceType} (mu : distr R T)
    (observe : T -> distr R (Value chBool)) :=
  \P_[dlet observe mu] (fun b => b).

Local Lemma positive_bind (T U : choiceType) (mu : distr R T) (next : T -> distr R U)
    (observe : U -> distr R (Value chBool)) :
  positive (dlet next mu) observe = \E_[mu] (fun z => positive (next z) observe).
Proof. by rewrite /positive dlet_dlet_ext pr_dlet. Qed.

Local Lemma positive_ret (T : choiceType) (z : T) observe :
  positive (dunit z) observe = \P_[observe z] (fun b => b).
Proof. by rewrite /positive dlet_unit_ext. Qed.

Local Lemma positiveE (T : choiceType) (mu : distr R T) observe :
  positive mu observe = \E_[mu] (fun z => \P_[observe z] (fun b => b)).
Proof. by rewrite /positive pr_dlet. Qed.

Local Lemma expectation_distance (T : choiceType) (mu : distr R T) (f g : T -> R) err :
  0 <= err -> (forall x, 0 <= f x <= 1) -> (forall x, 0 <= g x <= 1) ->
  (forall x, x \in dinsupp mu -> `|f x - g x| <= err) ->
  `|\E_[mu] f - \E_[mu] g| <= err.
Proof.
move=> err0 f01 g01 close.
have bounded (F : T -> R) : (forall x, 0 <= F x <= 1) -> \E?_[mu] F.
  move=> HF; apply: bounded_has_exp; exists 1 => x.
  by have /andP [lo hi] := HF x; rewrite ger0_norm.
have upper (F G : T -> R) :
    (forall x, 0 <= F x <= 1) -> (forall x, 0 <= G x <= 1) ->
    (forall x, x \in dinsupp mu -> F x - G x <= err) ->
    \E_[mu] F - \E_[mu] G <= err.
  move=> HF HG near.
  pose on_support x := if x \in dinsupp mu then F x else G x.
  have same : \E_[mu] F = \E_[mu] on_support.
    by apply: eq_exp => x Hx; rewrite /on_support Hx.
  have added : \E?_[mu] (fun x => G x + err).
    apply: bounded_has_exp; exists (1 + err) => x.
    have /andP [lo hi] := HG x.
    by rewrite ger0_norm ?lerD2r // addr_ge0.
  rewrite same lerBlDr addrC.
  apply: (@le_trans _ _ (\E_[mu] (fun x => G x + err))).
  - apply: le_exp => //.
    + by apply: bounded => x; rewrite /on_support; case: ifP.
    + move=> x; rewrite /on_support; case: ifP => Hx.
      * by rewrite addrC -lerBlDr; exact: near.
      * by rewrite lerDl.
  - have G0 x : 0 <= G x by case/andP: (HG x).
    rewrite (expect_add_pos mu G (fun _ => err) G0 (fun _ => err0)
      (bounded G HG) (has_expC mu err)) exp_cst.
    apply: lerD; first exact: le_refl.
    by rewrite -{2}(mul1r err); apply: ler_wpM2r => //; apply: le1_pr.
apply/ler_normlP; split.
- rewrite opprB; apply: upper => // x Hx.
  by have /ler_normlP [H _] := close x Hx; rewrite opprB in H.
- by apply: upper => // x Hx; have /ler_normlP [_ H] := close x Hx.
Qed.

Section ZeroKnowledge.

Context {Summary : choice_type}.
Definition challenge_op := mkopsig 1 (chProd residue residue) chBool.
Definition summarize_op := mkopsig 2 (chProd residue residue) Summary.
Definition verifier_interface : Interface := mkfmap [:: challenge_op; summarize_op].
Notation verifier := (package [interface] verifier_interface).

Local Definition challenge (V : verifier) s a := resolve V challenge_op (s, a).
Local Definition summarize (V : verifier) s z := resolve V summarize_op (s, z).

Definition real_round (V : verifier) (s w : residue) : raw_code Summary :=
  r ← sample nonce ;;
  b ← challenge V s ((r : Z) ^+ 2) ;;
  summarize V s (response r w b).

Local Definition guess_commitment (s r : residue) (guess : bool) : residue :=
  (r : Z) ^+ 2 * (if guess then (s : Z)^-1 else 1).

Local Definition finish_attempt (V : verifier) (s z : residue) (guess : bool) :
    raw_code (chProd chBool Summary) :=
  b ← challenge V s (guess_commitment s z guess) ;;
  summary ← summarize V s z ;;
  ret ((b == guess)%B, summary).

Definition simulated_attempt (V : verifier) (s : residue) : raw_code (chProd chBool Summary) :=
  z ← sample nonce ;;
  guess ← sample bit ;;
  finish_attempt V s z guess.

Local Definition tagged_real_round (V : verifier) (s w : residue) :
    raw_code (chProd chBool Summary) :=
  guess ← sample bit ;;
  r ← sample nonce ;;
  b ← challenge V s ((r : Z) ^+ 2) ;;
  summary ← summarize V s (response r w b) ;;
  ret ((b == guess)%B, summary).

Local Notation view := (prod_choiceType (Value Summary) (Value heap_type)).
Local Notation attempt_view := (prod_choiceType (Value (chProd chBool Summary)) (Value heap_type)).

Local Definition on_success (observe : view -> distr R (Value chBool))
    (z : attempt_view) : distr R (Value chBool) :=
  if fst (fst z) then observe (snd (fst z), snd z) else dunit false.

Local Lemma shift_commitment s w r guess :
  witness_for s w -> guess_commitment s (response r w guess) guess = ((r : Z) ^+ 2).
Proof.
move=> /andP [/eqP Hs Hunit].
rewrite /guess_commitment /response; case: guess; last by rewrite !mulr1.
by rewrite exprMn -Hs mulrK.
Qed.

Local Lemma nonce_reparam (T : choiceType) (next : residue -> distr R T) (w : residue) guess :
  (w : Z) \is a GRing.unit ->
  dlet next nonce.π2 = dlet (fun r => next (response r w guess)) nonce.π2.
Proof.
move=> Hw; case: guess.
- rewrite -{1}(nonce_shift w Hw).
  by apply: distr_ext => y; rewrite dlet_dmargin /response.
- by apply: eq_dlet => r; rewrite /response mulr1.
Qed.

Local Lemma attempt_observation V s w h observe :
  witness_for s w ->
  positive (Pr_code (simulated_attempt V s) h) (on_success observe) =
  positive (Pr_code (tagged_real_round V s w) h) (on_success observe).
Proof.
move=> Hw.
have unit_w : (w : Z) \is a GRing.unit.
  move/andP: Hw => [/eqP Hs Hu].
  by rewrite -(unitrX_pos (w : Z) (n := 2)) // -Hs.
have simE : Pr_code (simulated_attempt V s) h =
    \dlet_(g <- bit.π2) \dlet_(z <- nonce.π2) Pr_code (finish_attempt V s z g) h.
  rewrite /simulated_attempt Pr_code_sample (dlet_commut (A := bit.π2) (B := nonce.π2)).
  by apply: eq_dlet => r; rewrite Pr_code_sample.
rewrite simE /tagged_real_round Pr_code_sample !positive_bind.
apply: eq_exp => g _.
rewrite (nonce_reparam _ _ w g unit_w) Pr_code_sample !positive_bind.
apply: eq_exp => r _.
rewrite /finish_attempt (shift_commitment s w r g Hw) !Pr_code_bind !positive_bind.
apply: eq_exp => [[b h']] _.
case Hbg: ((b == g)%B).
- by move/eqP: Hbg => ->.
- have no_hit reply_value :
      positive (Pr_code (summary ← summarize V s reply_value ;;
        ret (false, summary)) h') (on_success observe) = 0.
    rewrite Pr_code_bind positive_bind -(exp0 (Pr_code (summarize V s reply_value) h')).
    by apply: eq_exp => [[summary h'']] _;
      rewrite Pr_code_ret positive_ret /on_success pr_dunit.
  transitivity (0 : R).
  + exact: (no_hit (response r w g)).
  + symmetry; exact: (no_hit (response r w b)).
Qed.

Local Lemma tagged_observation V s w h observe :
  positive (Pr_code (tagged_real_round V s w) h) (on_success observe) =
  positive (Pr_code (real_round V s w) h) observe / 2.
Proof.
have coinsE : Pr_code (tagged_real_round V s w) h =
    \dlet_(r <- nonce.π2)
    \dlet_(b <- Pr_code (challenge V s ((r : Z) ^+ 2)) h)
    \dlet_(z <- Pr_code (summarize V s (response r w (fst b))) (snd b))
    \dlet_(g <- bit.π2) Pr_code (ret (((fst b == g)%B), fst z)) (snd z).
  rewrite /tagged_real_round Pr_code_sample.
  transitivity (\dlet_(g <- bit.π2)
    \dlet_(r <- nonce.π2)
    \dlet_(b <- Pr_code (challenge V s ((r : Z) ^+ 2)) h)
    \dlet_(z <- Pr_code (summarize V s (response r w (fst b))) (snd b))
      Pr_code (ret (((fst b == g)%B), fst z)) (snd z)).
  - apply: eq_dlet => g; rewrite Pr_code_sample; apply: eq_dlet => r.
    rewrite Pr_code_bind; apply: eq_dlet => [[b h']].
    by rewrite Pr_code_bind.
  rewrite (dlet_commut (A := bit.π2) (B := nonce.π2)).
  apply: eq_dlet => r.
  rewrite (dlet_commut (A := bit.π2) (B := Pr_code (challenge V s ((r : Z) ^+ 2)) h)).
  apply: eq_dlet => [[b h']].
  rewrite (dlet_commut (A := bit.π2) (B := Pr_code (summarize V s (response r w b)) h')).
  by [].
rewrite coinsE /real_round Pr_code_sample !positive_bind [RHS]mulrC -expZ.
apply: eq_exp => r _.
cbn [GRing.mull_fun].
rewrite Pr_code_bind (positive_bind _ _ _ _ (on_success observe))
  (positive_bind _ _ _ _ observe) -expZ.
apply: eq_exp => [[b h']] _.
cbn [GRing.mull_fun fst snd].
rewrite (positive_bind _ _ _ _ (on_success observe))
  (positiveE _ (Pr_code (summarize V s (response r w b)) h') observe) -expZ.
apply: eq_exp => [[summary h'']] _.
cbn [GRing.mull_fun fst snd].
rewrite (positive_bind _ _ bit.π2 _ (on_success observe)) bit_expectation
  !Pr_code_ret !positive_ret /on_success /=.
by case: b; rewrite pr_dunit /= ?add0r ?addr0 mulrC.
Qed.

Local Definition verifier_address := 0%N.

Definition simulated_round V s attempts (fallback : Summary) : raw_code Summary :=
  result ← retry
    (restore_on_failure verifier_address
      (run_with_heap verifier_address (simulated_attempt V s))) attempts fallback ;;
  ret (snd result).

Definition verifier_lossless (V : verifier) : Prop :=
  (forall s a h, dweight (Pr_code (challenge V s a) h) = 1) /\
  (forall s z h, dweight (Pr_code (summarize V s z) h) = 1).

Local Lemma lossless_bind (T U : choiceType) (mu : distr R T) (f : T -> distr R U) :
  (forall z, dweight (f z) = 1) -> dweight (dlet f mu) = dweight mu.
Proof.
move=> H; rewrite pr_dlet -[RHS]mulr1 -exp_cst.
by apply: eq_exp => x _.
Qed.

Local Lemma real_round_weight V s w h :
  verifier_lossless V -> dweight (Pr_code (real_round V s w) h) = 1.
Proof.
move=> [Hchallenge Hsummarize].
rewrite /real_round Pr_code_sample lossless_bind ?nonce_weight // => r.
by rewrite Pr_code_bind lossless_bind ?Hchallenge // => [[b h']]; apply: Hsummarize.
Qed.

Local Lemma attempted_round_weight V s h :
  verifier_lossless V -> dweight (Pr_code (simulated_attempt V s) h) = 1.
Proof.
move=> [Hchallenge Hsummarize].
rewrite /simulated_attempt Pr_code_sample lossless_bind ?nonce_weight // => r.
rewrite Pr_code_sample lossless_bind; last first.
  move=> guess; rewrite /finish_attempt Pr_code_bind lossless_bind ?Hchallenge // => [[b h']].
  by rewrite Pr_code_bind lossless_bind ?Hsummarize // => [[summary h'']]; rewrite Pr_code_ret pr_dunit.
exact: bit_weight.
Qed.

Local Definition verifier_memory h := set_heap empty_heap (heap_location verifier_address) h.

Local Definition private_attempt V s :=
  restore_on_failure verifier_address (run_with_heap verifier_address (simulated_attempt V s)).

Local Lemma private_attemptE V s h :
  Pr_code (private_attempt V s) (verifier_memory h) =
  dlet (fun z : attempt_view =>
    @dunit _ attempt_view
      (fst z, verifier_memory (if fst (fst z) then snd z else h)))
    (Pr_code (simulated_attempt V s) h).
Proof.
rewrite /private_attempt restore_on_failure_spec /verifier_memory run_with_heap_spec dlet_dlet_ext.
apply: eq_dlet => [[[ok summary] h']].
rewrite dlet_unit_ext; case: ok; cbn [fst snd] => //.
by rewrite get_set_heap_eq set_heap_contract.
Qed.

Local Lemma private_attempt_observation V s w h observe :
  witness_for s w ->
  positive (Pr_code (private_attempt V s) (verifier_memory h)) (on_success observe) =
  positive (Pr_code (run_with_heap verifier_address (real_round V s w)) (verifier_memory h)) observe / 2.
Proof.
move=> Hw.
pose logical_observer := fun z : view => observe (fst z, verifier_memory (snd z)).
have simE : positive (Pr_code (private_attempt V s) (verifier_memory h)) (on_success observe) =
    positive (Pr_code (simulated_attempt V s) h) (on_success logical_observer).
  rewrite private_attemptE positive_bind [RHS]positiveE.
  apply: eq_exp => [[[ok summary] h']] _.
  by rewrite positive_ret /on_success /logical_observer; case: ok.
have realE : positive (Pr_code (run_with_heap verifier_address (real_round V s w))
      (verifier_memory h)) observe = positive (Pr_code (real_round V s w) h) logical_observer.
  rewrite /verifier_memory run_with_heap_spec positive_bind [RHS]positiveE.
  by apply: eq_exp => [[summary h']] _; rewrite positive_ret.
by rewrite simE realE (attempt_observation _ _ _ _ _ Hw) tagged_observation.
Qed.

Local Lemma private_attempt_miss V s w h :
  verifier_lossless V -> witness_for s w ->
  \P_[Pr_code (private_attempt V s) (verifier_memory h)] (fun z => ~~ fst (fst z)) = 1 / 2.
Proof.
move=> HV Hw.
pose sim := Pr_code (private_attempt V s) (verifier_memory h).
pose real := Pr_code (run_with_heap verifier_address (real_round V s w)) (verifier_memory h).
have full_sim : dweight sim = 1.
  rewrite /sim private_attemptE lossless_bind ?attempted_round_weight // => z.
  by rewrite pr_dunit.
have full_real : dweight real = 1.
  rewrite /real /verifier_memory run_with_heap_spec lossless_bind ?real_round_weight // => z.
  by rewrite pr_dunit.
have success :
    \P_[sim] (fun z => fst (fst z)) =
    positive sim (on_success (fun _ : view => dunit true)).
  rewrite positiveE pr_exp; apply: eq_exp => [[[ok summary] h']] _.
  by rewrite /on_success; case: ok; rewrite pr_dunit.
have real_all : positive real (fun _ : view => dunit true) = 1.
  rewrite positiveE -full_real (pr_exp real predT).
  by apply: eq_exp => z _; rewrite pr_dunit.
change (\P_[sim] (predC (fun z => fst (fst z))) = 1 / 2).
rewrite pr_predC full_sim success /sim (private_attempt_observation _ _ _ _ _ Hw).
by rewrite -/real real_all half_complement.
Qed.

Local Lemma private_round_zk V s w h attempts fallback observe :
  verifier_lossless V -> witness_for s w ->
  `|positive (Pr_code (simulated_round V s attempts fallback) (verifier_memory h)) observe -
    positive (Pr_code (run_with_heap verifier_address (real_round V s w)) (verifier_memory h)) observe|
  <= (1 / 2) ^+ attempts.
Proof.
move=> HV Hw.
pose real := positive (Pr_code (run_with_heap verifier_address (real_round V s w))
    (verifier_memory h)) observe.
pose after := fun z : attempt_view => observe (snd (fst z), snd z).
have range_real : 0 <= real <= 1 by rewrite /real /positive ge0_pr le1_pr.
have restore := @restore_private_on_failure (Value Summary) verifier_address
    (simulated_attempt V s) empty_heap h.
have once : positive (Pr_code (private_attempt V s) (verifier_memory h))
    (fun z => if ~~ fst (fst z) then dunit false else after z) =
    (1 - \P_[Pr_code (private_attempt V s) (verifier_memory h)] (fun z => ~~ fst (fst z))) * real.
  have -> : (fun z : attempt_view => if ~~ fst (fst z) then dunit false else after z) =
      on_success observe.
    apply: boolp.funext => z; case: z => [[ok summary] h'].
    by case: ok.
  rewrite (private_attempt_miss _ _ _ _ HV Hw) (private_attempt_observation _ _ _ _ _ Hw).
  by rewrite -/real half_complement mul1r mulrC.
have bound := @retry_observation_bound (Value Summary) (private_attempt V s)
    (verifier_memory h) after real restore range_real once attempts fallback.
rewrite (private_attempt_miss _ _ _ _ HV Hw) in bound.
rewrite /simulated_round -/private_attempt Pr_code_bind positive_bind.
have observationE : \E_[Pr_code (retry (private_attempt V s) attempts fallback) (verifier_memory h)]
      (fun z => positive (Pr_code (ret (snd (fst z))) (snd z)) observe) =
    positive (Pr_code (retry (private_attempt V s) attempts fallback) (verifier_memory h)) after.
  rewrite [RHS]positiveE; apply: eq_exp => [[[ok summary] h']] _.
  by rewrite Pr_code_ret positive_ret.
by rewrite observationE.
Qed.

Definition real_game V s w (observe : Summary -> heap -> distr R (Value chBool)) :=
  positive (Pr_code (real_round V s w) empty_heap) (fun z : view => observe (fst z) (snd z)).

Definition ideal_game V s attempts fallback (observe : Summary -> heap -> distr R (Value chBool)) :=
  positive (Pr_code (simulated_round V s attempts fallback) (verifier_memory empty_heap))
    (fun z : view => observe (fst z) (get_heap (snd z) (heap_location verifier_address))).

Theorem fiat_shamir_statistical_zk V s w attempts fallback observe :
  verifier_lossless V -> witness_for s w ->
  `|ideal_game V s attempts fallback observe - real_game V s w observe| <= (1 / 2) ^+ attempts.
Proof.
move=> HV Hw.
have H := private_round_zk V _ _ empty_heap attempts fallback
  (fun z : view => observe (fst z) (get_heap (snd z) (heap_location verifier_address))) HV Hw.
rewrite /ideal_game /real_game.
have -> : positive (Pr_code (real_round V s w) empty_heap)
      (fun z : view => observe (fst z) (snd z)) =
    positive (Pr_code (run_with_heap verifier_address (real_round V s w)) (verifier_memory empty_heap))
      (fun z : view => observe (fst z) (get_heap (snd z) (heap_location verifier_address))).
  rewrite (positiveE _ (Pr_code (real_round V s w) empty_heap))
    /verifier_memory run_with_heap_spec positive_bind.
  by apply: eq_exp => [[summary h']] _; rewrite positive_ret /= get_set_heap_eq.
exact: H.
Qed.

Fixpoint repeat_rounds (round : raw_code Summary) (rounds : nat) (last : Summary) :
    raw_code Summary :=
  match rounds with
  | O => ret last
  | S remaining => summary ← round ;; repeat_rounds round remaining summary
  end.

Local Lemma real_memory_support V s w h (z : view) :
  z \in dinsupp (Pr_code (run_with_heap verifier_address (real_round V s w)) (verifier_memory h)) ->
  exists h', snd z = verifier_memory h'.
Proof.
rewrite /verifier_memory run_with_heap_spec.
move/dinsupp_dlet=> [[summary h'] _ H].
have Hnz : (@dunit R view (summary, verifier_memory h')) z != 0 := H.
move: Hnz; rewrite dunit1E pnatr_eq0 eqb0 negbK => /eqP <-.
by exists h'.
Qed.

Local Lemma private_repeated_zk V s w attempts rounds fallback last h observe :
  verifier_lossless V -> witness_for s w ->
  let real := run_with_heap verifier_address (real_round V s w) in
  let ideal := simulated_round V s attempts fallback in
  `|positive (Pr_code (repeat_rounds ideal rounds last) (verifier_memory h)) observe -
    positive (Pr_code (repeat_rounds real rounds last) (verifier_memory h)) observe|
  <= rounds%:R * (1 / 2) ^+ attempts.
Proof.
move=> HV Hw; cbn zeta.
pose real := run_with_heap verifier_address (real_round V s w).
pose ideal := simulated_round V s attempts fallback.
fold real ideal.
pose err : R := (1 / 2) ^+ attempts.
have err0 : 0 <= err by rewrite /err exprn_ge0 ?mul1r ?invr_ge0 ?ler0n.
elim: rounds h last => [h last|n IH h last].
- by rewrite /= subrr normr0 mul0r.
- pose dr := Pr_code real (verifier_memory h).
  pose di := Pr_code ideal (verifier_memory h).
  pose rest round (z : view) := dlet observe (Pr_code (repeat_rounds round n (fst z)) (snd z)).
  have layer (round next : raw_code Summary) :
      positive (Pr_code (summary ← round ;; repeat_rounds next n summary) (verifier_memory h)) observe =
      positive (Pr_code round (verifier_memory h)) (rest next).
    by rewrite /positive Pr_code_bind dlet_dlet_ext.
  cbn [repeat_rounds].
  rewrite (layer ideal ideal) (layer real real).
  fold di dr err.
  have tail : `|positive dr (rest ideal) - positive dr (rest real)| <= n%:R * err.
    rewrite !positiveE; apply: expectation_distance; first by rewrite mulr_ge0 ?ler0n.
    * by move=> x; rewrite ge0_pr le1_pr.
    * by move=> x; rewrite ge0_pr le1_pr.
    * move=> z /real_memory_support [h' Heq].
      rewrite /rest Heq /positive /err.
      exact: IH.
  have first : `|positive di (rest ideal) - positive dr (rest ideal)| <= err.
    exact: (private_round_zk V s w h attempts fallback (rest ideal) HV Hw).
  rewrite -(subrKA (positive dr (rest ideal)) (positive di (rest ideal))
    (- positive dr (rest real))).
  apply: (le_trans (ler_normD _ _)).
  rewrite -(addn1 n) natrD mulrDl (mul1r err) (addrC (n%:R * err) err).
  exact: lerD first tail.
Qed.

Definition real_repeated_game V s w rounds fallback
    (observe : Summary -> heap -> distr R (Value chBool)) :=
  positive (Pr_code (repeat_rounds (run_with_heap verifier_address (real_round V s w))
    rounds fallback) (verifier_memory empty_heap))
    (fun z : view => observe (fst z) (get_heap (snd z) (heap_location verifier_address))).

Definition ideal_repeated_game V s attempts rounds fallback
    (observe : Summary -> heap -> distr R (Value chBool)) :=
  positive (Pr_code (repeat_rounds (simulated_round V s attempts fallback)
    rounds fallback) (verifier_memory empty_heap))
    (fun z : view => observe (fst z) (get_heap (snd z) (heap_location verifier_address))).

Theorem fiat_shamir_iterated_zk V s w attempts rounds fallback observe :
  verifier_lossless V -> witness_for s w ->
  `|ideal_repeated_game V s attempts rounds fallback observe -
    real_repeated_game V s w rounds fallback observe| <= rounds%:R * (1 / 2) ^+ attempts.
Proof. exact: private_repeated_zk. Qed.

End ZeroKnowledge.

Definition commit_op := mkopsig 1 residue residue.
Definition respond_op := mkopsig 2 chBool residue.
Definition prover_interface : Interface := mkfmap [:: commit_op; respond_op].
Notation prover := (package [interface] prover_interface).

Local Definition commit (P : prover) (s : residue) := resolve P commit_op s.
Local Definition respond (P : prover) (b : bool) := resolve P respond_op b.
Local Definition reply := chProd chBool residue.

Local Definition trial (P : prover) : raw_code reply :=
  b ← sample bit ;;
  z ← respond P b ;;
  ret (b, z).

Definition acceptance_game (P : prover) (s : residue) : raw_code chBool :=
  a ← commit P s ;;
  result ← trial P ;;
  ret (verify s a (fst result) (snd result)).

Local Definition good_pair s a (first second : reply) :=
  [&& fst first != fst second, verify s a (fst first) (snd first) &
    verify s a (fst second) (snd second)].

Local Definition extract_pair s a (first second : reply) : chOption residue :=
  if good_pair s a first second then
    Some (if fst first then recover_witness (snd second) (snd first)
          else recover_witness (snd first) (snd second))
  else None.

Definition extract (P : prover) (s : residue) (initial : heap) : raw_code (chOption residue) :=
  '(a, (first, second)) ← fork_after 0 (commit P s) (fun _ => trial P) (fun _ => trial P) initial ;;
  ret (extract_pair s a first second).

Lemma fiat_shamir_extract_valid P s initial :
  ValidCode (heap_locations 0) [interface] (extract P s initial).
Proof.
have commit_valid : ValidCode (locs P) [interface] (commit P s).
  apply: (@valid_resolve _ _ _ _ _ _ (pack_valid P)).
  by rewrite /prover_interface /fhas /= !setmE.
have trial_valid : ValidCode (locs P) [interface] (trial P).
  rewrite /trial; apply: valid_sampler => b; apply: valid_bind.
  - apply: (@valid_resolve _ _ _ _ _ _ (pack_valid P)).
    by rewrite /prover_interface /fhas /= !setmE.
  - by move=> z; apply: valid_ret.
rewrite /extract; apply: valid_bind.
- exact: (@fork_after_valid _ _ _ _ _ _ _ _ _ _ commit_valid
    (fun _ => trial_valid) (fun _ => trial_valid)).
- by case=> a [first second]; apply: valid_ret.
Qed.

Local Definition success c h := \P_[Pr_code c h] (fun z => fst z).
Local Definition valid_witness s (w : chOption residue) :=
  if w is Some root then witness_for s root else false.
Local Definition extraction_probability P s h :=
  \P_[Pr_code (extract P s h) empty_heap] (fun z => valid_witness s (fst z)).

Local Lemma extract_pair_valid s a first second :
  valid_witness s (extract_pair s a first second) = good_pair s a first second.
Proof.
rewrite /extract_pair; case G: (good_pair s a first second); last by [].
move/and3P: G => [different Hfirst Hsecond].
case: first second different Hfirst Hsecond => [[|] z0] [[|] z1] //= _ H0 H1.
- exact: (fiat_shamir_special_soundness s a z1 z0 H1 H0).
- exact: (fiat_shamir_special_soundness s a z0 z1 H0 H1).
Qed.

Local Notation checkpoint := (prod_choiceType (Value residue) (Value heap_type)).
Local Notation trial_result := (prod_choiceType (Value reply) (Value heap_type)).
Local Definition trials P (state : checkpoint) := Pr_code (trial P) (snd state).
Local Definition trial_bit (z : trial_result) := fst (fst z).
Local Definition trial_accepts s (state : checkpoint) (z : trial_result) :=
  verify s (fst state) (trial_bit z) (snd (fst z)).

Local Lemma trial_mass P state (wanted : bool) :
  \P_[trials P state] (fun z => (trial_bit z == wanted)%B) <= 1 / 2.
Proof.
rewrite /trials /trial Pr_code_sample pr_dlet bit_expectation.
have branch b :
    \P_[Pr_code (z ← respond P b ;; ret (b, z)) (snd state)]
      (fun z => (trial_bit z == wanted)%B) =
    dweight (Pr_code (respond P b) (snd state)) * ((b == wanted)%B)%:R.
  rewrite Pr_code_bind pr_dlet -exp_cst.
  by apply: eq_exp => [[z h]] _; rewrite Pr_code_ret pr_dunit.
rewrite !branch; clear branch; case: wanted; rewrite /= ?mulr1 ?mulr0 ?add0r ?addr0;
  by rewrite ler_pdivrMr ?ltr0n // divfK ?pnatr_eq0 // le1_pr.
Qed.

Local Lemma acceptanceE P s h :
  success (acceptance_game P s) h =
  \E_[Pr_code (commit P s) h] (fun state => \P_[trials P state] (trial_accepts s state)).
Proof.
rewrite /success /acceptance_game Pr_code_bind pr_dlet.
apply: eq_exp => [[a mem]] _.
rewrite /trials Pr_code_bind pr_dlet [RHS]pr_exp.
by apply: eq_exp => [[result mem']] _; rewrite Pr_code_ret pr_dunit.
Qed.

Local Lemma extractionE P s h :
  extraction_probability P s h =
  \E_[Pr_code (commit P s) h] (fun state =>
    \E_[trials P state] (fun first =>
      \P_[trials P state] (fun second =>
        [&& trial_accepts s state first, trial_accepts s state second &
            trial_bit first != trial_bit second]))).
Proof.
rewrite /extraction_probability /extract Pr_code_bind fork_after_sound
  (dlet_dlet_ext (t := Pr_code (commit P s) h)) pr_dlet.
apply: eq_exp => [[a mem]] _.
rewrite (dlet_dlet_ext (t := trials P (a, mem))) pr_dlet.
apply: eq_exp => first _.
rewrite (dlet_dlet_ext (t := trials P (a, mem))) pr_dlet [RHS]pr_exp.
apply: eq_exp => second _.
rewrite dlet_unit_ext; case: first second => [[b z] h1] [[b' z'] h2].
rewrite Pr_code_ret pr_dunit /= extract_pair_valid /good_pair /trial_accepts /trial_bit /=.
by case: (verify s a b z); case: (verify s a b' z'); case: (b == b')%B.
Qed.

Theorem fiat_shamir_proof_of_knowledge P s h :
  let eps := success (acceptance_game P s) h in
  eps ^+ 2 - eps / 2 <= extraction_probability P s h.
Proof.
rewrite /= acceptanceE extractionE [(_ / 2)]mulrC.
apply: (@distinct_challenge_bound R checkpoint trial_result _ (Pr_code (commit P s) h)
  (trials P) (trial_accepts s) trial_bit); first by rewrite invr_ge0 ler0n.
move=> state b; have H := trial_mass P state b.
by rewrite mul1r in H.
Qed.

Theorem fiat_shamir_soundness P s h :
  (forall w, ~~ witness_for s w) -> success (acceptance_game P s) h <= 1 / 2.
Proof.
move=> false_statement.
have zero : extraction_probability P s h = 0.
  rewrite /extraction_probability; apply: pr_pred0_eq.
  by case=> [[w|] mem] //; rewrite /valid_witness /= (negbTE (false_statement w)).
have H := fiat_shamir_proof_of_knowledge P s h.
rewrite /= zero expr2 -mulrBr in H.
case E: (success (acceptance_game P s) h == 0)%B.
- by move/eqP: E => ->; rewrite mul1r invr_ge0 ler0n.
- have Hp : 0 < success (acceptance_game P s) h by rewrite lt_def E ge0_pr.
  rewrite mul1r.
  by move: H; rewrite -(mulr0 (success (acceptance_game P s) h))
    ler_pM2l // subr_le0.
Qed.

Fixpoint repeat_verification (round : raw_code chBool) (rounds : nat) : raw_code chBool :=
  match rounds with
  | O => ret true
  | S remaining =>
      accepted ← round ;;
      if accepted then repeat_verification round remaining else ret false
  end.

Theorem fiat_shamir_iterated_completeness s w rounds h :
  witness_for s w -> success (repeat_verification (honest_round s w) rounds) h = 1.
Proof.
move=> Hw; elim: rounds h => [h|n IH h].
- by rewrite /success /= Pr_code_ret pr_dunit.
- rewrite /success; cbn [repeat_verification].
  rewrite Pr_code_bind pr_dlet
    -(honest_round_complete s w h Hw) pr_exp.
  apply: eq_exp => [[ok h']] _; case: ok.
  + exact: IH.
  + by rewrite Pr_code_ret pr_dunit.
Qed.

Theorem fiat_shamir_iterated_soundness P s rounds h :
  (forall w, ~~ witness_for s w) ->
  success (repeat_verification (acceptance_game P s) rounds) h <= (1 / 2) ^+ rounds.
Proof.
move=> Hfalse; elim: rounds h => [h|n IH h].
- by rewrite /success /= Pr_code_ret pr_dunit expr0.
- rewrite /success; cbn [repeat_verification].
  rewrite Pr_code_bind pr_dlet exprSr.
  pose d := Pr_code (acceptance_game P s) h.
  pose tail := (1 / 2 : R) ^+ n.
  have tail_ge0 : 0 <= tail by rewrite exprn_ge0 ?mul1r ?invr_ge0 ?ler0n.
  apply: (@le_trans _ _ (tail * \P_[d] (fun z => fst z))).
  + rewrite pr_exp -expZ; apply: le_exp.
    * apply: bounded_has_exp; exists 1 => z.
      by rewrite ger0_norm ?ge0_pr ?le1_pr.
    * apply: has_expZ; exact: summable_pr.
    * move=> [ok h']; cbn [GRing.mull_fun fst snd]; case: ok.
      -- by rewrite mulr1; apply: IH.
      -- by rewrite mulr0 Pr_code_ret pr_dunit.
  + by apply: ler_wpM2l => //; exact: fiat_shamir_soundness.
Qed.

End FiatShamir.
