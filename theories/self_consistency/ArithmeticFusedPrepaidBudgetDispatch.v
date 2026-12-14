(** The weighted memory family uses the original frame preparation and
    leaf deductions.  Only product, lambda and application receive a strict
    induction hypothesis in the normalized source dispatch. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedPrepaidBudgetScale ArithmeticFusedMemorySource
 ArithmeticFusedStagedDispatch ArithmeticFusedMemoryDispatch.
Module ArithmeticFusedPrepaidBudgetDispatch.
Module W:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Module Old:=ArithmeticFusedMemoryDispatch.ArithmeticFusedMemoryDispatch.
Module D:=ArithmeticFusedStagedDispatch.ArithmeticFusedStagedDispatch.
Module S:=ArithmeticFusedMemorySource.ArithmeticFusedMemorySource.
Definition methods:D.methods W.observation.
Proof.
 refine (D.Methods W.observation Old.ready
   (D.source_ready _ Old.methods) (D.move_ready _ Old.methods) (D.at_window _ Old.methods) _).
 intros G P data g k C kind code A ready typed.
 exact (D.leaf_spec _ Old.methods G P data (W.absolute (S.observer data) g) k C kind code A ready typed).
Defined.
Definition structural:=D.structural W.observation methods.
Definition critical:=D.critical W.observation methods.
Definition dispatch:=D.dispatch W.observation methods.
Definition original_typing:=D.original_typing W.observation methods.
End ArithmeticFusedPrepaidBudgetDispatch.
Print Assumptions ArithmeticFusedPrepaidBudgetDispatch.methods.
Print Assumptions ArithmeticFusedPrepaidBudgetDispatch.original_typing.
