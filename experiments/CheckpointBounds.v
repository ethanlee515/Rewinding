From Stdlib Require Import Utf8.
Set Warnings "-notation-overridden,-ambiguous-paths,-notation-incompatible-prefix".
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype bigop order algebra.
From mathcomp Require Import reals realsum functions numfun distr arithmetic_tactic.

Import GRing.Theory Num.Theory Order.Theory.
Open Scope ring_scope.
Set SsrOldRewriteGoalsOrder.

Section Bounds.
Context {R : realType}.

Lemma expect_add_pos {T : choiceType} (D : {distr T / R}) (f g : T -> R) :
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) ->
  \E?_[D] f -> \E?_[D] g ->
  \E_[D] (fun x => f x + g x) = \E_[D] f + \E_[D] g.
Proof.
move=> f0 g0 sf sg.
have F0 x : 0 <= f x * D x by rewrite mulr_ge0.
have G0 x : 0 <= g x * D x by rewrite mulr_ge0.
rewrite /esp -[in RHS](psum_sum F0) -[in RHS](psum_sum G0).
rewrite -(psumD F0 G0 sf sg) psum_sum; last by move=> x; rewrite /= addr_ge0.
by apply eq_sum => x /=; rewrite mulrDl.
Qed.

Context {T : choiceType} (D : {distr T / R}).

Local Lemma int_interval f (M : R) :
  (forall x : T, 0 <= f x /\ f x <= M) -> \E?_[D] f.
Proof.
move=> H; apply: bounded_has_exp; exists M => x.
by have [Hx HM] := H x; rewrite ger0_norm.
Qed.

(** [a] and [b] are the probabilities of two successful openings
    conditional on the checkpoint. *)
Lemma two_openings (a b : T -> R) :
  (forall x, 0 <= a x /\ a x <= 1) ->
  (forall x, 0 <= b x /\ b x <= 1) ->
  \E_[D] a + \E_[D] b <= 1 + \E_[D] (fun x => a x * b x).
Proof.
move=> Ha Hb.
have ab x : 0 <= a x * b x /\ a x * b x <= 1.
  have [a0 a1] := Ha x; have [b0 b1] := Hb x.
  split; first exact: mulr_ge0.
  rewrite -[leRHS](mulr1 1); exact: ler_pM.
have H : \E_[D] (fun x => a x + b x) <= \E_[D] (fun x => 1 + a x * b x).
  apply: le_exp.
  - apply: (int_interval _ 2) => x; have [? ?] := Ha x; have [? ?] := Hb x; split; lra.
  - apply: (int_interval _ 2) => x; have [? ?] := ab x; split; lra.
  - move=> x; have [_ H1] := Ha x; have [_ H2] := Hb x.
    have Hprod : 0 <= (1-a x)*(1-b x) by rewrite mulr_ge0 // subr_ge0.
    nra.
rewrite (expect_add_pos D a b (fun x => (proj1 (Ha x))) (fun x => (proj1 (Hb x))) (int_interval _ 1 Ha) (int_interval _ 1 Hb)) in H.
rewrite (expect_add_pos D (fun _ => 1) (fun x => a x * b x) (fun _ => ler01) (fun x => (proj1 (ab x))) (has_exp1 D) (int_interval _ 1 ab)) in H.
rewrite exp_cst mulr1 in H.
have Hmass := le1_pr predT D.
lra.
Qed.

(** The mass missing from a subdistribution contributes zero success. *)
Lemma square_checkpoint (f : T -> R) :
  (forall x, 0 <= f x /\ f x <= 1) ->
  (\E_[D] f)^2 <= \E_[D] (fun x => (f x)^2).
Proof.
move=> Hf.
pose p := \E_[D] f.
have p0 : 0 <= p.
  rewrite /p -[leLHS](exp0 D); apply: le_exp; try exact: has_exp0; try exact: (int_interval _ 1 Hf).
  by move=> x; case: (Hf x).
have p1 : p <= 1.
  apply: exp_le_bd => // x; have [f0 f1] := Hf x; by rewrite ger0_norm.
have fsq x : 0 <= (f x)^2 /\ (f x)^2 <= 1.
  have [f0 f1] := Hf x; split; first exact: sqr_ge0.
  nra.
have H : \E_[D] (fun x => (2 * p) * f x) <= \E_[D] (fun x => (f x)^2 + p^2).
  apply: le_exp.
  - apply: (int_interval _ 2) => x; have [? ?] := Hf x; split; nra.
  - apply: (int_interval _ 2) => x; have [? ?] := fsq x; split; nra.
  - move=> x; have := sqr_ge0 (f x - p); nra.
rewrite (expect_add_pos D (fun x => (f x)^2) (fun _ => p^2) (fun x => (proj1 (fsq x))) (fun _ => sqr_ge0 p) (int_interval _ 1 fsq) (has_expC D _)) in H.
rewrite (expZ D f (2 * p)) in H.
rewrite exp_cst -/p in H.
have Hmass := le1_pr predT D.
have Hscale : \P_[D] predT * p^2 <= 1 * p^2 by apply: ler_wpM2r; [exact: sqr_ge0 | exact: Hmass].
change (p^2 <= \E_[D] (fun x => (f x)^2)).
nra.
Qed.
End Bounds.

Section ChallengeFork.

Context {R : realType} {State Trial : choiceType} {Challenge : eqType}.
Variable checkpoint : {distr State / R}.
Variable trial : State -> {distr Trial / R}.
Variable accepts : State -> pred Trial.
Variable challenge : Trial -> Challenge.

Local Definition one_success s := \P_[trial s] (accepts s).

Local Definition two_distinct s first :=
  \P_[trial s] (fun second =>
    [&& accepts s first, accepts s second & challenge first != challenge second]).

Local Lemma expectation_bounds {T : choiceType} (d : {distr T / R}) f :
  (forall x, 0 <= f x /\ f x <= 1) -> 0 <= \E_[d] f /\ \E_[d] f <= 1.
Proof.
move=> H; have Hexp := int_interval d f 1 H.
split.
- rewrite -[0](exp0 d); apply: le_exp; first exact: has_exp0.
  + exact: Hexp.
  + by move=> x; have [] := H x.
- apply: exp_le_bd => // x.
  by have [lo hi] := H x; rewrite ger0_norm.
Qed.

(** One trial may fail to produce a response. [cap] bounds the mass of
    any particular challenge in the result subdistribution. *)
Lemma distinct_challenge_bound cap :
  0 <= cap ->
  (forall s e, \P_[trial s] (fun t => challenge t == e) <= cap) ->
  (\E_[checkpoint] one_success)^2 - cap * \E_[checkpoint] one_success
  <= \E_[checkpoint] (fun s => \E_[trial s] (two_distinct s)).
Proof.
move=> cap0 challenge_mass.
have one_bounds s : 0 <= one_success s /\ one_success s <= 1.
  by split; [apply: ge0_pr | apply: le1_pr].
have pair_bounds s t : 0 <= two_distinct s t /\ two_distinct s t <= 1.
  by split; [apply: ge0_pr | apply: le1_pr].
have both_bound s :
    (one_success s)^2 <= \E_[trial s] (two_distinct s) + cap * one_success s.
  pose indicator t := ((accepts s t)%:R : R).
  have indicator_bounds t : 0 <= indicator t /\ indicator t <= 1.
    by rewrite /indicator; case: (accepts s t); split; rewrite ?ler01.
  have term_bound t :
      one_success s * indicator t <= two_distinct s t + cap * indicator t.
    rewrite /indicator /two_distinct.
    case H: (accepts s t).
    - rewrite !mulr1 /one_success.
      rewrite (prID _ [pred u | challenge u == challenge t]).
      have diag :
          \P_[trial s] [predI accepts s & [pred u | challenge u == challenge t]] <= cap.
        apply: le_trans (challenge_mass s (challenge t)).
        by apply: subset_pr => u; rewrite !inE; move/andP=> [].
      have <- :
          \P_[trial s] [predI accepts s & predC [pred u | challenge u == challenge t]]
          = \P_[trial s] (fun u => [&& true, accepts s u & challenge t != challenge u]).
        by apply: eq_pr => u; rewrite !inE /= eq_sym.
      lra.
    - rewrite !mulr0 addr0; exact: ge0_pr.
  have term_integrable : \E?_[trial s] (fun t => cap * indicator t).
    apply: bounded_has_exp; exists cap => t.
    by rewrite /indicator; case: (accepts s t); rewrite ?mulr0 ?mulr1 ?normr0 ?ger0_norm.
  have termE : \E_[trial s] (fun t => one_success s * indicator t)
      <= \E_[trial s] (fun t => two_distinct s t + cap * indicator t).
    apply: le_exp; last exact: term_bound.
    - apply: has_expZ. exact: (int_interval (trial s) indicator 1 indicator_bounds).
    - apply: (int_interval _ _ (1 + cap)) => t.
      have [p0 p1] := pair_bounds s t.
      have [i0 i1] := indicator_bounds t.
      split; [exact: addr_ge0 p0 (mulr_ge0 cap0 i0) |].
      apply: lerD p1 _.
      by rewrite -{2}[cap]mulr1; apply: ler_wpM2l.
  rewrite (expect_add_pos (trial s) (two_distinct s) (fun t => cap * indicator t)
    (fun t => proj1 (pair_bounds s t))
    (fun t => mulr_ge0 cap0 (proj1 (indicator_bounds t)))
    (int_interval (trial s) (two_distinct s) 1 (pair_bounds s)) term_integrable) in termE.
  rewrite !expZ /indicator -pr_exp in termE.
  change ((one_success s)^+2 <= \E_[trial s] (two_distinct s) + cap * one_success s).
  by rewrite expr2; exact: termE.
have pair_exp_bounds s : 0 <= \E_[trial s] (two_distinct s) /\ \E_[trial s] (two_distinct s) <= 1.
  exact: expectation_bounds.
have H : \E_[checkpoint] (fun s => (one_success s)^2) <=
    \E_[checkpoint] (fun s => \E_[trial s] (two_distinct s) + cap * one_success s).
  apply: le_exp; last exact: both_bound.
  - apply: (int_interval _ _ 1) => s; have [lo hi] := one_bounds s.
    split; first exact: sqr_ge0.
    change ((one_success s)^+2 <= 1).
    by rewrite expr2 -[leRHS](mulr1 1); apply: ler_pM.
  - apply: (int_interval _ _ (1 + cap)) => s; have [lo hi] := pair_exp_bounds s.
    have [p0 p1] := one_bounds s.
    split; first exact: addr_ge0 lo (mulr_ge0 cap0 p0).
    apply: lerD hi _.
    by rewrite -{2}[cap]mulr1; apply: ler_wpM2l.
have cap_integrable : \E?_[checkpoint] (fun s => cap * one_success s).
  apply: has_expZ. exact: (int_interval checkpoint one_success 1 one_bounds).
rewrite (expect_add_pos checkpoint _ _ (fun s => proj1 (pair_exp_bounds s))
  (fun s => mulr_ge0 cap0 (proj1 (one_bounds s)))
  (int_interval checkpoint _ 1 pair_exp_bounds) cap_integrable) expZ in H.
have sq := square_checkpoint checkpoint one_success one_bounds.
lra.
Qed.

End ChallengeFork.
