From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetFullSource PRAMWireGrade RAMStencilGrade.
Import ListNotations.
(** The record and word counts are binary. Only the bit width is supplied
    as a narrow scalar. Every loop index and port count remains narrow. *)
Definition input_flags:=[false;false;true].
Theorem linear_source mode:linear(source mode)=true.
Proof. destruct mode;vm_compute;reflexivity. Qed.
Theorem concrete_source mode:concrete(source mode)=true.
Proof. destruct mode;vm_compute;reflexivity. Qed.
Theorem graded_source mode:graded input_flags(source mode)=true.
Proof. destruct mode;vm_compute;reflexivity. Qed.
