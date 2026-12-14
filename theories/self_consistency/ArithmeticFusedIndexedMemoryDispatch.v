(** The weighted memory family uses the original frame preparation and
    leaf deductions.  Only product, lambda and application receive a strict
    induction hypothesis in the normalized source dispatch. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedIndexedMemoryLeaf ArithmeticFusedIndexedMemoryFamily ArithmeticFusedPrepaidBudgetScale ArithmeticFusedMemorySource
 ArithmeticFusedStagedDispatch ArithmeticFusedMemoryDispatch.
Module ArithmeticFusedIndexedMemoryDispatch.
Module W:=ArithmeticFusedIndexedMemoryFamily.ArithmeticFusedIndexedMemoryFamily.
Module Old:=ArithmeticFusedMemoryDispatch.ArithmeticFusedMemoryDispatch.
Module D:=ArithmeticFusedStagedDispatch.ArithmeticFusedStagedDispatch.
Module S:=ArithmeticFusedMemorySource.ArithmeticFusedMemorySource.
Definition methods:D.methods W.observation.
Proof.
 refine (D.Methods W.observation Old.ready
   (D.source_ready _ Old.methods) (D.move_ready _ Old.methods) (D.at_window _ Old.methods) _).
 intros G P data g k C kind code A [physical0 model credit] typed.
 destruct physical0 as [s k0 n0 w e Z width_eq bound_eq orig fund common small paid].
 eapply ArithmeticFusedIndexedMemoryLeaf.leaf;try eassumption. rewrite width_eq;exact credit.
Defined.
Definition structural:=D.structural W.observation methods.
Definition critical:=D.critical W.observation methods.
Definition dispatch:=D.dispatch W.observation methods.
Definition original_typing:=D.original_typing W.observation methods.
End ArithmeticFusedIndexedMemoryDispatch.
Print Assumptions ArithmeticFusedIndexedMemoryDispatch.methods.
Print Assumptions ArithmeticFusedIndexedMemoryDispatch.original_typing.
