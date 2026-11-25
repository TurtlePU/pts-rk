(** The initialized map carrier covers the input seed. Large auxiliary
    model capacities do not enter the data bound used for initialization. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCallBounds
 ArithmeticCallEnvelope ArithmeticJointReadbackSetup ArithmeticJointReadbackData
 ArithmeticJointReadbackResources ArithmeticJointReadbackInitialResources ArithmeticJointReadbackInitialSetup
 ArithmeticReplacementCodeSetup ArithmeticHereditaryProgram ArithmeticWorkerWorkBounds ArithmeticReadbackMassResources.
Module ArithmeticJointReadbackInputTransfer.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup
 ArithmeticJointReadbackResources.ArithmeticJointReadbackResources
 ArithmeticJointReadbackInitialResources.ArithmeticJointReadbackInitialResources
 ArithmeticJointReadbackInitialSetup.ArithmeticJointReadbackInitialSetup.
Definition map_cover G B V M Q H R T S J Z O N L
 (HM:derives G (conditions (parameters B V M Q H R T S J Z O N L))) :
 derives G (Le Q (map_bound (parameters B V M Q H R T S J Z O N L))).
Proof.
 pose proof (initial G B V M Q H R T S J Z O N L (ArithmeticWorkerWorkBounds.maximum M) Q Q Q
  (reflexive _ _) (reflexive _ _) (reflexive _ _) (reflexive _ _)) as HC.
 eapply transitive;[|exact (ArithmeticReplacementCodeSetup.scope_capacity G _ _ _ _ _ (raw_models G _ HM))].
 eapply transitive;[|exact (ArithmeticCallBounds.call_field G
  (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope)
  [context_limit (parameters B V M Q H R T S J Z O N L);
   context_limit (parameters B V M Q H R T S J Z O N L);
   Exp (code_log (parameters B V M Q H R T S J Z O N L))] 2)].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply ArithmeticCallEnvelope.enlarge;[exact (current_code G _ _ _ _ _ _ _ _ HC)|].
 apply seed_envelope,reflexive.
Defined.
End ArithmeticJointReadbackInputTransfer.
Print Assumptions ArithmeticJointReadbackInputTransfer.map_cover.
