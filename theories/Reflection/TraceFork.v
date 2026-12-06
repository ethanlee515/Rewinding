From Stdlib Require Import Utf8.
Set Warnings "-ambiguous-paths,-notation-overridden,-notation-incompatible-format".
From mathcomp Require Import ssreflect ssrbool eqtype choice ssrnat seq bigop order algebra distr reals realsum.
From extructures Require Import ord fmap.
From SSProve Require Import NominalPrelude.
From SSProve.Crypt Require Import Axioms Casts.
From SSProve.Crypt.nominal Require Import Pr.
From Mending.NextMessage Require Import Trace.
From Rewinding.Reflection Require Import HeapState Fork.

Import PackageNotation pkg_heap GRing.Theory Num.Theory Order.Theory.
Local Open Scope package_scope.
Local Open Scope ring_scope.
Set SsrOldRewriteGoalsOrder.

Section TraceFork.

Context {Request Reply : choice_type}.
Variable challenge_id : ident.

Definition challenge_signature := mkopsig challenge_id Request chBool.
Definition challenge_interface : Interface := mkfmap [:: challenge_signature].

Definition fair_challenge : Op := (chBool; duni [:: false; true]).

Local Notation point := (prod_choiceType Request packed_trace_t).
Local Notation reply := (prod_choiceType (Value chBool) Reply).

Local Definition suspend {T : choice_type} (program : raw_code T) trace : raw_code point :=
  '(status, local_trace) ← run_until_next_call_aux program challenge_id trace ;;
  if status is inl argument then
    if unpickle argument is Some request then ret (request, local_trace)
    else invalid_trace_code
  else invalid_trace_code.

(** A checkpoint consists of the first challenge request and its trace.
    Its heap is the actual heap left by the prefix of the current execution. *)
Definition challenge_checkpoint (program : raw_code Reply) := suspend program [::].

Definition challenge_trial (program : raw_code Reply) (trace : packed_trace_t) : raw_code reply :=
  bit ← sample fair_challenge ;;
  opening ← code_link (continue_after_call program (unpack_trace trace) bit) emptym ;;
  ret (bit, opening).

(** This interpreter gives the prover one challenge. An early return or a
    second challenge call aborts the run. *)
Fixpoint one_challenge (program : raw_code Reply) : raw_code (prod_choiceType Request reply) :=
  match program with
  | ret _ => invalid_trace_code
  | opr o argument continuation =>
      match coerce argument : option Request with
      | Some request =>
          bit ← sample fair_challenge ;;
          match coerce bit : option (tgt o) with
          | Some answer =>
              opening ← code_link (continuation answer) emptym ;;
              ret (request, (bit, opening))
          | None => invalid_trace_code
          end
      | None => invalid_trace_code
      end
  | getr l k => getr l (fun x => one_challenge (k x))
  | putr l x k => putr l x (one_challenge k)
  | sampler op k => sampler op (fun x => one_challenge (k x))
  end.

Local Lemma challenge_signature_unique o :
  fhas challenge_interface o -> o = challenge_signature.
Proof.
move/fhas_set_case => [<- // | H].
by case: (fhas_empty o H).
Qed.

Local Lemma suspend_valid (T : choice_type) L (program : raw_code T) trace :
  ValidCode L challenge_interface program -> ValidCode L [interface] (suspend program trace).
Proof.
move=> H; move: trace.
elim: H => [x|o x k Ho Hk IH|l k Hl Hk IH|l x k Hl Hk IH|op k Hk IH] trace.
- apply: valid_sampler => x'; exact: valid_ret.
- move: x k Hk IH; rewrite (challenge_signature_unique o Ho) => x k Hk IH.
  rewrite /suspend /challenge_signature /= eqxx /bind pickleK.
  exact: valid_ret.
- exact: valid_getr Hl (fun x => IH x _).
- exact: valid_putr Hl (IH _).
- exact: valid_sampler (fun x => IH x _).
Qed.

Lemma challenge_checkpoint_valid L program :
  ValidCode L challenge_interface program ->
  ValidCode L [interface] (challenge_checkpoint program).
Proof. exact: suspend_valid. Qed.

Local Lemma valid_reject_calls T L I (program : raw_code T) :
  ValidCode L I program -> ValidCode L [interface] (code_link program emptym).
Proof.
elim=> [x|o x k Ho Hk IH|l k Hl Hk IH|l x k Hl Hk IH|op k Hk IH]; cbn [code_link].
- exact: valid_ret.
- apply: valid_bind.
  rewrite /resolve emptymE.
  by apply: valid_sampler => y; apply: valid_ret.
- exact: valid_getr Hl IH.
- exact: valid_putr Hl IH.
- exact: valid_sampler IH.
Qed.

(** The public transcript wrapper forwards the first request to the
    verifier. It closes the continuation against an empty import table so
    a second request aborts. Linking the wrapper supplies the verifier. *)
Fixpoint challenge_transcript (program : raw_code Reply) :
    raw_code (prod_choiceType Request reply) :=
  match program with
  | ret _ => invalid_trace_code
  | opr o argument continuation =>
      match coerce argument : option Request with
      | Some request =>
          answer ← op o ⋅ argument ;;
          match coerce answer : option bool with
          | Some bit =>
              opening ← code_link (continuation answer) emptym ;;
              ret (request, (bit, opening))
          | None => invalid_trace_code
          end
      | None => invalid_trace_code
      end
  | getr l k => getr l (fun x => challenge_transcript (k x))
  | putr l x k => putr l x (challenge_transcript k)
  | sampler op k => sampler op (fun x => challenge_transcript (k x))
  end.

Definition fair_challenge_oracle : raw_package :=
  mkfmap [:: (challenge_id, mkdef Request chBool (fun _ => sampler fair_challenge (@ret chBool)))].

Local Lemma resolve_fair_challenge x :
  resolve fair_challenge_oracle challenge_signature x = sampler fair_challenge (@ret chBool).
Proof.
rewrite /resolve /fair_challenge_oracle /challenge_signature /= setmE eqxx.
change (@coerce_kleisli Request Request chBool chBool
  (fun _ => sampler fair_challenge (@ret chBool)) x = sampler fair_challenge (@ret chBool)).
by rewrite coerce_kleisliE.
Qed.

Theorem one_challenge_is_linked L program :
  ValidCode L challenge_interface program ->
  code_link (challenge_transcript program) fair_challenge_oracle = one_challenge program.
Proof.
move=> H.
elim: H => [x|o x k Ho Hk IH|l k Hl Hk IH|l x k Hl Hk IH|op k Hk IH].
- by [].
- move: x k Hk IH; rewrite (challenge_signature_unique o Ho) => x k Hv IH.
  change (coerce x : option Request) with (@coerce Request Request x).
  rewrite /challenge_transcript /one_challenge coerceE /= -/challenge_signature
    resolve_fair_challenge.
  cbn [bind].
  f_equal; apply: boolp.funext => b.
  have decoded : odd (pickle b) = b by have [= ->] := pickleK b.
  rewrite decoded code_link_bind.
  by rewrite (@code_link_closed _ L _ _ (@valid_reject_calls _ L challenge_interface _ (Hv b))).
- cbn [challenge_transcript one_challenge code_link].
  by f_equal; apply: boolp.funext.
- by cbn [challenge_transcript one_challenge code_link]; rewrite IH.
- cbn [challenge_transcript one_challenge code_link].
  by f_equal; apply: boolp.funext.
Qed.

Local Lemma valid_continue (T : choice_type) L I (program residual : raw_code T) trace :
  ValidCode L I program ->
  continue_from_trace program trace = Some residual ->
  ValidCode L I residual.
Proof.
elim: trace program => [|entry trace IH] program Hv.
- by rewrite continue_from_trace_nil; move=> [<-].
case: Hv => [x|o x k Ho Hk|l k Hl Hk|l x k Hl Hk|op k Hk] //=.
- case: (decode_call_entry o entry) => [y|] //; exact: IH (Hk y).
- case: (decode_get_entry l entry) => [y|] //; exact: IH (Hk y).
- by case: entry => //; apply: IH.
- case: (decode_sample_entry op entry) => [y|] //; exact: IH (Hk y).
Qed.

Local Lemma valid_challenge_trial L program trace :
  ValidCode L challenge_interface program ->
  ValidCode L [interface] (challenge_trial program trace).
Proof.
move=> Hv; apply: valid_sampler => b; apply: valid_bind; last by move=> x; apply: valid_ret.
apply: (@valid_reject_calls _ L challenge_interface).
rewrite /continue_after_call.
case E: (continue_from_trace _ _) => [residual|].
- exact: (@valid_continue Reply L challenge_interface program residual _ Hv E).
- by apply: valid_sampler => x; apply: valid_ret.
Qed.

(** The factorization theorem preserves the result and final heap of a
    single execution, before any rewind is introduced. *)
Local Lemma one_challenge_aux L (root program : raw_code Reply) trace h :
  ValidCode L challenge_interface program ->
  continue_from_trace root trace = Some program ->
  Pr_code (p ← suspend program trace ;;
           result ← challenge_trial root (snd p) ;;
           ret (fst p, result)) h = Pr_code (one_challenge program) h.
Proof.
move=> H; move: trace h.
elim: H => [x|o x k Ho Hk IH|l k Hl Hk IH|l x k Hl Hk IH|op k Hk IH] trace h Htrace.
- by rewrite /suspend /one_challenge /= /invalid_trace_code !Pr_code_sample !dlet_null_ext.
- move: x k Hk IH Htrace; rewrite (challenge_signature_unique o Ho) => x k Hk IH Htrace.
  rewrite /suspend /challenge_trial /challenge_signature /= eqxx /bind pickleK
    unpack_pack_trace !coerceE !Pr_code_sample.
  apply: eq_dlet => b.
  have decoded : odd (pickle b) = b by have [= ->] := pickleK b.
  rewrite (@continue_after_call_at_trace Request chBool Reply challenge_id root trace x k b Htrace)
    decoded.
  rewrite !Pr_code_bind dlet_dlet_ext.
  by apply: eq_dlet => [[opening h']]; rewrite Pr_code_ret dlet_unit_ext Pr_code_ret.
- cbn [one_challenge suspend run_until_next_call_aux bind].
  rewrite !Pr_code_get; apply: IH.
  by rewrite (continue_from_trace_rcons _ _ _ _ Htrace) /= /decode_get_entry pickleK
    continue_from_trace_nil.
- cbn [one_challenge suspend run_until_next_call_aux bind].
  rewrite !Pr_code_put; apply: IH.
  by rewrite (continue_from_trace_rcons _ _ _ _ Htrace) /= continue_from_trace_nil.
- cbn [one_challenge suspend run_until_next_call_aux bind].
  rewrite !Pr_code_sample; apply: eq_dlet => x; apply: IH.
  by rewrite (continue_from_trace_rcons _ _ _ _ Htrace) /= /decode_sample_entry pickleK
    continue_from_trace_nil.
Qed.

Theorem one_challenge_factor L program h :
  ValidCode L challenge_interface program ->
  Pr_code (p ← challenge_checkpoint program ;;
           result ← challenge_trial program (snd p) ;;
           ret (fst p, result)) h = Pr_code (one_challenge program) h.
Proof.
move=> H; apply: one_challenge_aux H _.
exact: continue_from_trace_nil.
Qed.

Lemma fair_challenge_expectation (f : bool -> R) :
  \E_[fair_challenge.π2] f = (f false + f true) / 2.
Proof.
rewrite /esp (sum_finseq (r := [:: false; true])); last by case.
- by rewrite !big_cons big_nil addr0 /fair_challenge /= !duni1E /= !mul1r -mulrDl.
- by [].
Qed.

Lemma challenge_trial_mass program trace h (wanted : bool) :
  \P_[Pr_code (challenge_trial program trace) h] (fun z => (fst (fst z) == wanted)%B)
    <= 1 / 2.
Proof.
rewrite /challenge_trial Pr_code_sample pr_dlet fair_challenge_expectation.
have branch b :
    \P_[Pr_code (opening ← code_link (continue_after_call program (unpack_trace trace) b) emptym ;;
                 ret (b, opening)) h] (fun z => (fst (fst z) == wanted)%B) =
    dweight (Pr_code (code_link (continue_after_call program (unpack_trace trace) b) emptym) h)
      * ((b == wanted)%B)%:R.
  rewrite Pr_code_bind pr_dlet -exp_cst.
  by apply: eq_exp => [[z h']] _; rewrite Pr_code_ret pr_dunit.
rewrite !branch; clear branch; case: wanted; rewrite /= ?mulr1 ?mulr0 ?add0r ?addr0;
  by rewrite ler_pdivrMr ?ltr0n // divfK ?pnatr_eq0 // le1_pr.
Qed.

(** Both continuations consume the very same trace and start from the heap
    returned by the prefix. The second is run after restoring that heap. *)
Definition fork_challenge address program initial :
    raw_code (prod_choiceType point (prod_choiceType reply reply)) :=
  fork_after address (challenge_checkpoint program)
    (fun p => challenge_trial program (snd p))
    (fun p => challenge_trial program (snd p)) initial.

Lemma fork_challenge_valid address L program initial :
  ValidCode L challenge_interface program ->
  ValidCode (heap_locations address) [interface] (fork_challenge address program initial).
Proof.
move=> Hv; apply: (@fork_after_valid _ _ _ _ _ _ _ _ L [interface]).
- exact: (challenge_checkpoint_valid L program Hv).
- by move=> p; apply: valid_challenge_trial.
- by move=> p; apply: valid_challenge_trial.
Qed.

Theorem fork_challenge_joint address program initial ambient :
  Pr_code (fork_challenge address program initial) ambient =
  \dlet_(p <- Pr_code (challenge_checkpoint program) initial)
  \dlet_(left <- Pr_code (challenge_trial program (snd (fst p))) (snd p))
  \dlet_(right <- Pr_code (challenge_trial program (snd (fst p))) (snd p))
  dunit ((fst p, (fst left, fst right)),
    set_heap ambient (heap_location address) (snd right)).
Proof. exact: fork_after_sound. Qed.

End TraceFork.
