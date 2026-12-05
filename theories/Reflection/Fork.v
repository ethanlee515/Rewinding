From Stdlib Require Import Utf8.
Set Warnings "-ambiguous-paths,-notation-overridden,-notation-incompatible-format".
From mathcomp Require Import ssreflect choice distr.
From SSProve Require Import NominalPrelude.
From SSProve.Crypt Require Import Casts.
From SSProve.Crypt.nominal Require Import Pr.
From Rewinding.Reflection Require Import HeapState.

Import PackageNotation pkg_heap.
Local Open Scope package_scope.
Set SsrOldRewriteGoalsOrder.

Local Lemma run_with_heap_bind address (A B : choiceType) (c : raw_code A)
    (h ambient : heap) (k : A -> raw_code B) :
  Pr_code (x ← run_with_heap address c ;; k x)
    (set_heap ambient (heap_location address) h) =
  \dlet_(z <- Pr_code c h)
    Pr_code (k (fst z)) (set_heap ambient (heap_location address) (snd z)).
Proof.
rewrite Pr_code_bind run_with_heap_spec (dlet_dlet_ext (t := Pr_code c h)).
by apply: eq_dlet => z; rewrite dlet_unit_ext.
Qed.

(** Use one reserved cell for the component's private state. Save the heap
    after initialization, then restore it between the two branches. *)
Definition fork_after address {X U V : choiceType} (init : raw_code X)
    (left : X -> raw_code U) (right : X -> raw_code V) initial_heap :
    raw_code (prod_choiceType X (prod_choiceType U V)) :=
  set_state address initial_heap ;;
  x ← run_with_heap address init ;;
  saved ← get_state address ;;
  u ← run_with_heap address (left x) ;;
  set_state address saved ;;
  v ← run_with_heap address (right x) ;;
  ret (x, (u, v)).

Lemma fork_after_sound address {X U V : choiceType} (init : raw_code X)
    (left : X -> raw_code U) (right : X -> raw_code V) hi ambient :
  Pr_code (fork_after address init left right hi) ambient =
  dlet (fun z : prod_choiceType X (Value heap_type) =>
    dlet (fun u : prod_choiceType U (Value heap_type) =>
      dlet (fun v : prod_choiceType V (Value heap_type) =>
        @dunit _ (prod_choiceType (prod_choiceType X (prod_choiceType U V)) (Value heap_type))
          ((fst z, (fst u, fst v)), set_heap ambient (heap_location address) (snd v)))
        (Pr_code (right (fst z)) (snd z)))
      (Pr_code (left (fst z)) (snd z))) (Pr_code init hi).
Proof.
rewrite /fork_after Pr_code_bind set_state_spec dlet_unit_ext run_with_heap_bind.
apply: eq_dlet => [[x h]].
rewrite Pr_code_bind get_state_spec dlet_unit_ext get_set_heap_eq run_with_heap_bind.
apply: eq_dlet => [[u hu]].
rewrite Pr_code_bind set_state_spec dlet_unit_ext set_heap_contract run_with_heap_bind.
apply: eq_dlet => [[v hv]].
by rewrite Pr_code_ret.
Qed.

Lemma fork_after_valid address {X U V : choiceType} (init : raw_code X)
    (left : X -> raw_code U) (right : X -> raw_code V) hi L I :
    ValidCode L I init ->
    (forall x, ValidCode L I (left x)) ->
    (forall x, ValidCode L I (right x)) ->
    ValidCode (heap_locations address) I (fork_after address init left right hi).
Proof.
move=> Hinit Hleft Hright.
cbn [fork_after get_state set_state bind].
apply: valid_putr; first exact: fhas_set.
apply: valid_bind; first exact: (@run_with_heap_valid address X init L I Hinit).
move=> x; apply: valid_getr; first exact: fhas_set.
move=> saved; apply: valid_bind.
  exact: (@run_with_heap_valid address U (left x) L I (Hleft x)).
move=> u; apply: valid_putr; first exact: fhas_set.
apply: valid_bind; first exact: (@run_with_heap_valid address V (right x) L I (Hright x)).
move=> v; exact: valid_ret.
Qed.
