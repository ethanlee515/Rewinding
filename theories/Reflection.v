From Stdlib Require Import Utf8.
Set Warnings "-ambiguous-paths,-notation-overridden,-notation-incompatible-format".
From mathcomp Require Import ssreflect choice distr.
From extructures Require Import ord fmap.
From SSProve.Crypt Require Import Package.
From SSProve.Crypt.nominal Require Import Pr.
From Rewinding.Reflection Require Export HeapState.

(** EasyCrypt's rewindability contract with the private heap as its own
    snapshot. Reading preserves the ambient heap. Restoring writes only
    the reserved cell. The point masses also give losslessness. *)
Definition RewProp (address : nat) (save : raw_code (Value heap_type))
    (restore : heap -> raw_code (Value chUnit)) : Prop :=
  (forall ambient,
    Pr_code save ambient = dunit (get_heap ambient (heap_location address), ambient)) /\
  (forall saved ambient,
    Pr_code (restore saved) ambient = dunit (tt, set_heap ambient (heap_location address) saved)).

Theorem compile_package_rew_prop address {I E} (p : package I E) :
  RewProp address
    (resolve (compile_package address p) (get_state_op E) tt)
    (resolve (compile_package address p) (set_state_op E)).
Proof.
split.
- move=> ambient. by rewrite resolve_get_state get_state_spec.
- move=> saved ambient. by rewrite resolve_set_state set_state_spec.
Qed.
