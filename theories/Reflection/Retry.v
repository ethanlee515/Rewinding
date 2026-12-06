From Stdlib Require Import Utf8.
Set Warnings "-ambiguous-paths,-notation-overridden,-notation-incompatible-format".
From mathcomp Require Import ssreflect ssrbool eqtype choice order algebra distr reals realsum arithmetic_tactic.
From SSProve Require Import NominalPrelude.
From SSProve.Crypt Require Import Axioms Package Casts.
From SSProve.Crypt.nominal Require Import Pr.
From Rewinding.Reflection Require Import HeapState.

Import PackageNotation pkg_heap GRing.Theory Num.Theory Order.Theory.
Local Open Scope package_scope.
Local Open Scope ring_scope.
Set SsrOldRewriteGoalsOrder.

Section Retry.

Context {A : choiceType}.
Notation result := (prod_choiceType (Value chBool) A).
Notation outcome := (prod_choiceType result (Value heap_type)).

Definition restore_on_failure address (attempt : raw_code result) : raw_code result :=
  saved ← get_state address ;;
  r ← attempt ;;
  if fst r then ret r else set_state address saved ;; ret r.

Lemma restore_on_failure_spec address attempt h :
  Pr_code (restore_on_failure address attempt) h =
  dlet (fun z : outcome =>
    @dunit _ outcome (fst z, if fst (fst z) then snd z else
      set_heap (snd z) (heap_location address) (get_heap h (heap_location address))))
    (Pr_code attempt h).
Proof.
rewrite /restore_on_failure Pr_code_bind get_state_spec dlet_unit_ext Pr_code_bind.
apply: eq_dlet => [[[ok value] h']]; cbn [fst snd].
case: ok; first exact: Pr_code_ret.
by rewrite Pr_code_bind set_state_spec dlet_unit_ext Pr_code_ret.
Qed.

(** At the retry limit, return the last attempt's result. With zero attempts,
    return the supplied default. *)
Fixpoint retry (attempt : raw_code result) (attempts : nat) (fallback : A) : raw_code result :=
  match attempts with
  | O => ret (false, fallback)
  | S remaining =>
      r ← attempt ;;
      if fst r then ret r else retry attempt remaining (snd r)
  end.

Local Notation failed := (fun z : outcome => ~~ fst (fst z)).

Lemma restore_private_on_failure address (attempt : raw_code result) ambient saved :
  let initial := set_heap ambient (heap_location address) saved in
  forall z : outcome,
    z \in dinsupp (Pr_code (restore_on_failure address (run_with_heap address attempt)) initial) ->
    failed z -> snd z = initial.
Proof.
cbn zeta.
set initial := set_heap ambient (heap_location address) saved.
set restored := Pr_code (restore_on_failure address (run_with_heap address attempt)) initial.
set bad := fun z : outcome => failed z && (snd z != initial).
have Hbad : \P_[restored] bad = 0.
  rewrite /restored restore_on_failure_spec /initial run_with_heap_spec dlet_dlet_ext.
  rewrite pr_dlet -[RHS](exp0 (Pr_code attempt saved)).
  apply: eq_exp => [[[ok value] h'] _].
  rewrite dlet_unit_ext pr_dunit /bad; case: ok.
  - by [].
  - by rewrite /= get_set_heap_eq set_heap_contract eqxx.
move=> z /dinsuppP Hsupported Hfailed.
apply/eqP; apply/negPn/negP=> Hwrong.
apply: Hsupported.
apply: (pr_eq0 Hbad).
change (bad z).
by apply/andP.
Qed.

(** EasyCrypt's retry invariant, restricted to the support of a single attempt.
    The same starting memory therefore determines the law of every new attempt. *)
Theorem retry_failure_probability (attempt : raw_code result) h :
  (forall z : outcome, z \in dinsupp (Pr_code attempt h) -> failed z -> snd z = h) ->
  forall attempts fallback,
    \P_[Pr_code (retry attempt attempts fallback) h] failed =
    (\P_[Pr_code attempt h] failed) ^+ attempts.
Proof.
move=> restores; elim=> [|attempts IH] fallback.
- by rewrite Pr_code_ret pr_dunit expr0.
- rewrite /= Pr_code_bind pr_dlet exprSr (pr_exp (Pr_code attempt h) failed) -expZ.
  apply: eq_exp => [[[ok value] h']] Hsupport.
  case: ok Hsupport => Hsupport; cbn [GRing.mull_fun fst snd].
  + by rewrite Pr_code_ret pr_dunit mulr0.
  + have -> : h' = h := restores _ Hsupport isT.
    by rewrite IH mulr1 (pr_exp (Pr_code attempt h) failed).
Qed.

Local Lemma expectation_on_failure (mu : distr R outcome) (accept : outcome -> R) (p : R) :
  0 <= p <= 1 -> (forall z, 0 <= accept z <= 1) ->
  \E_[mu] (fun z => if failed z then p else accept z) =
  p * \P_[mu] failed + \E_[mu] (fun z => if failed z then 0 else accept z).
Proof.
move=> /andP [p_ge0 p_le1] bounded.
have finite : \E?_[mu] (fun z => if failed z then p else accept z).
  apply: bounded_has_exp; exists 1 => z.
  have /andP [a_ge0 a_le1] := bounded z.
  by case: (failed z); rewrite ger0_norm.
rewrite {1}/esp (sumID failed finite) (pr_exp mu failed) -expZ /esp.
congr (_ + _); apply: eq_sum => z; cbn [GRing.mull_fun].
all: by case: (failed z); rewrite /= ?mulr0 ?mul1r ?mulr1 ?mul0r ?mul0r.
Qed.

(** The successful contribution to a distinguisher's probability. The
    observation may use the summary and the verifier's final memory. *)
Theorem retry_success_probability (attempt : raw_code result) h
    (observe : outcome -> distr R (Value chBool)) (real : R) :
  (forall z : outcome, z \in dinsupp (Pr_code attempt h) -> failed z -> snd z = h) ->
  let miss := \P_[Pr_code attempt h] failed in
  let accepted := fun z : outcome => if failed z then dunit false else observe z in
  \P_[dlet accepted (Pr_code attempt h)] (fun b => b) = (1 - miss) * real ->
  forall attempts fallback,
    \P_[dlet accepted (Pr_code (retry attempt attempts fallback) h)] (fun b => b) =
    (1 - miss ^+ attempts) * real.
Proof.
move=> restores miss accepted accepted_once.
elim=> [|attempts IH] fallback.
- by rewrite Pr_code_ret dlet_unit_ext /accepted /= pr_dunit expr0 subrr mul0r.
- rewrite /= Pr_code_bind dlet_dlet_ext pr_dlet.
  pose estimate := fun z => \P_[observe z] (fun b => b).
  pose next := \P_[dlet accepted (Pr_code (retry attempt attempts fallback) h)] (fun b => b).
  have range (T : choiceType) (d : distr R T) event : 0 <= \P_[d] event <= 1.
    by rewrite ge0_pr le1_pr.
  transitivity (\E_[Pr_code attempt h] (fun z => if failed z then next else estimate z)).
  + apply: eq_exp => [[[ok value] h']] Hz; cbn [fst snd].
    case: ok Hz => Hz.
    * by rewrite Pr_code_ret dlet_unit_ext /accepted /estimate.
    * have -> : h' = h := restores _ Hz isT.
      by rewrite IH /next IH.
  rewrite expectation_on_failure; [|exact: range|by move=> z; apply: range].
  have single : \E_[Pr_code attempt h] (fun z => if failed z then 0 else estimate z) =
      (1 - miss) * real.
    rewrite -accepted_once pr_dlet.
    by apply: eq_exp => z _; rewrite /accepted /estimate; case: (failed z); rewrite ?pr_dunit.
  rewrite single /next IH exprSr.
  fold miss.
  by rewrite mulrAC -mulrDl mulrBl mul1r addrC addrA subrK.
Qed.

(** When a successful attempt agrees with the real experiment, the entire
    difference is bounded by the probability of making it to the retry limit
    without a success. The observer may still see the last failed summary. *)
Theorem retry_observation_bound (attempt : raw_code result) h
    (observe : outcome -> distr R (Value chBool)) (real : R) :
  (forall z : outcome, z \in dinsupp (Pr_code attempt h) -> failed z -> snd z = h) ->
  0 <= real <= 1 ->
  let miss := \P_[Pr_code attempt h] failed in
  let accepted := fun z : outcome => if failed z then dunit false else observe z in
  \P_[dlet accepted (Pr_code attempt h)] (fun b => b) = (1 - miss) * real ->
  forall attempts fallback,
    `|\P_[dlet observe (Pr_code (retry attempt attempts fallback) h)] (fun b => b) - real|
      <= miss ^+ attempts.
Proof.
move=> restores /andP [real_ge0 real_le1] miss accepted once attempts fallback.
pose retries := Pr_code (retry attempt attempts fallback) h.
pose on_miss := fun z : outcome => if failed z then observe z else dunit false.
pose answer := fun z => \P_[observe z] (fun b => b).
have finite : \E?_[retries] answer.
  apply: bounded_has_exp; exists 1 => z.
  by rewrite /answer ger0_norm ?ge0_pr ?le1_pr.
have split_result :
    \P_[dlet observe retries] (fun b => b) =
    \P_[dlet accepted retries] (fun b => b) + \P_[dlet on_miss retries] (fun b => b).
  rewrite !pr_dlet -/answer {1}/esp (sumID failed finite) addrC.
  congr (_ + _); apply: eq_sum => z; rewrite /accepted /on_miss /answer;
    by case: (failed z); rewrite /= ?pr_dunit ?mul0r ?mul0r ?mul1r.
have miss_bound : \P_[dlet on_miss retries] (fun b => b) <= \P_[retries] failed.
  rewrite pr_dlet pr_exp.
  apply: le_exp.
  - apply: bounded_has_exp; exists 1 => z.
    by rewrite ger0_norm ?ge0_pr ?le1_pr.
  - exact: summable_pr.
  - move=> z; by rewrite /on_miss; case: (failed z); rewrite ?pr_dunit ?le1_pr.
have first_success := retry_success_probability attempt h observe real restores once attempts fallback.
have all_miss := retry_failure_probability attempt h restores attempts fallback.
fold retries in first_success, all_miss.
rewrite split_result first_success mulrBl mul1r.
pose misses := \P_[dlet on_miss retries] (fun b => b).
pose tail := miss ^+ attempts.
change (`|real - tail * real + misses - real| <= tail).
rewrite (addrAC (real - tail * real) misses (- real)).
rewrite (addrAC real (- (tail * real)) (- real)) subrr add0r addrC ler_norml.
rewrite all_miss in miss_bound.
have q_ge0 : 0 <= miss ^+ attempts by rewrite exprn_ge0 ?ge0_pr.
have weight_ge0 : 0 <= miss ^+ attempts * real := mulr_ge0 q_ge0 real_ge0.
have weight_le : miss ^+ attempts * real <= miss ^+ attempts.
  by rewrite -{2}(mulr1 (miss ^+ attempts)); apply: ler_wpM2l.
apply/andP; split.
- rewrite -[(- _)%R]sub0r.
  exact: lerB (ge0_pr _ _) weight_le.
- rewrite -{2}(subr0 tail).
  exact: lerB miss_bound weight_ge0.
Qed.

Corollary private_retry_failure_probability address (attempt : raw_code result) ambient saved
    attempts fallback :
  let initial := set_heap ambient (heap_location address) saved in
  let run := restore_on_failure address (run_with_heap address attempt) in
  \P_[Pr_code (retry run attempts fallback) initial] failed =
    (\P_[Pr_code run initial] failed) ^+ attempts.
Proof.
cbn zeta.
apply: retry_failure_probability.
exact: restore_private_on_failure.
Qed.

End Retry.

Section ApproximateRetry.

Context {A : choiceType}.
Local Notation result := (prod_choiceType (Value chBool) A).
Local Notation outcome := (prod_choiceType result (Value heap_type)).
Local Notation failed := (fun z : outcome => ~~ fst (fst z)).

(** [conditional] is the observer's probability conditioned on the
    attempt succeeding. The error from the attempt itself is paid once. *)
Theorem retry_observation_approx (attempt : raw_code result) h
    (observe : outcome -> distr R (Value chBool)) (conditional real error : R) :
  (forall z : outcome, z \in dinsupp (Pr_code attempt h) -> failed z -> snd z = h) ->
  0 <= conditional <= 1 ->
  `|conditional - real| <= error ->
  let miss := \P_[Pr_code attempt h] failed in
  let accepted := fun z : outcome => if failed z then dunit false else observe z in
  \P_[dlet accepted (Pr_code attempt h)] (fun b => b) = (1 - miss) * conditional ->
  forall attempts fallback,
    `|\P_[dlet observe (Pr_code (retry attempt attempts fallback) h)] (fun b => b) - real|
    <= error + miss ^+ attempts.
Proof.
move=> restored in_range approximate miss accepted one_attempt attempts fallback.
have H := @retry_observation_bound A attempt h observe conditional restored in_range
  one_attempt attempts fallback.
fold miss in H.
pose simulated := \P_[dlet observe (Pr_code (retry attempt attempts fallback) h)] (fun b => b).
change (`|simulated - real| <= error + miss ^+ attempts).
have -> : simulated - real = (conditional - real) + (simulated - conditional) by lra.
apply: le_trans (lerD approximate H).
exact: ler_normD.
Qed.

End ApproximateRetry.
