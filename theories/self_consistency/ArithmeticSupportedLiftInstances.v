(** Actual worker and next-model instances, with binder bounds and Code
    guards derived from the source replacement and its normal environment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNaturalitySetup
 ArithmeticTypedEnvironmentSyntax ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax
 ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerOperations ArithmeticPolynomialWorkerScope
 ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards ArithmeticJointWorkerHelpers
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticScopeSerialization
 ArithmeticSupportedLiftNumerics.
Module ArithmeticSupportedLiftInstances.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics.
Definition worker N L (a:nat->term):=ArithmeticBoundedWorkerLimits.instance N L
 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16).
Definition output N L C (a:nat->term):=ArithmeticJointWorkerHelpers.instance N L
 (ArithmeticJointWorkerData.next_data N L C) (a 0) (a 1) (a 2) (a 3).
Definition range G N L C : derives G (Le (ArithmeticBoundedWorkerLimits.data_worker N L)
 (ArithmeticJointWorkerData.next_data N L C)).
Proof. apply ArithmeticJointWorkerDataGuards.worker_data. Defined.
Definition source_bound G N L C : derives G (Le (ArithmeticHereditaryNormalSetup.worker_bound N)
 (ArithmeticJointWorkerData.next_data N L C)).
Proof. eapply transitive;[apply forget_successor,forget_successor,ArithmeticBoundedWorkerLimits.data_cover_0|apply range]. Defined.
Definition depth G N L C r l Z A T
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T)) :
 derives G (Le (Succ l) (ArithmeticJointWorkerData.next_data N L C)).
Proof.
 eapply transitive;[|apply range].
 eapply transitive;[|apply ArithmeticBoundedWorkerLimits.data_cover_0].
 apply successor_monotone,successor_right.
 apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;l;Z;A;T] 1 HW).
Defined.
Definition original_field G N r l Z A T j
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T)) :
 derives G (Le (nth j [r;l;Z;A;T] Zero) (ArithmeticHereditaryNormalSetup.worker_bound N)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;l;Z;A;T] j HW). Defined.
Definition field G N L C D r l Z A T j
 (HD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T)) :
 derives G (Le (nth j [r;l;Z;A;T] Zero) D).
Proof. eapply transitive;[exact (original_field G N r l Z A T j HW)|].
 eapply transitive;[exact (source_bound G N L C)|exact HD]. Defined.
Definition scope_capacity G N L C : derives G (Le
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope
 [ArithmeticBoundedWorkerLimits.data_worker N L;ArithmeticBoundedWorkerLimits.data_worker N L;ArithmeticBoundedWorkerLimits.data_worker N L])
 (ArithmeticJointWorkerData.next_data N L C)).
Proof. apply ArithmeticJointWorkerDataGuards.scope;apply extend_left. Defined.
Definition declaration_code G N L C a C0 R0 N0 h W D q r l Z A T
 (HM:derives G (ArithmeticBoundedWorkerSetup.conditions (worker N L a)))
 (HQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected C0 R0 N0 h W D q)))
 (HD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (HE:derives G (ArithmeticHereditaryNormalSyntax.environment N l Z)) :
 derives G (fact (ArithmeticTypingOffsetParameters.out_original (selected C0 R0 N0 h W D q))
 (Succ (ArithmeticTypingOffsetParameters.out_bound (selected C0 R0 N0 h W D q))) Code [T]).
Proof.
 eapply ArithmeticScopeSerialization.scope_code.
 - exact (ArithmeticBoundedWorkerSetup.scope_model G (worker N L a) HM).
 - exact (ArithmeticTypingOffsetModels.target_original G _ HQ).
 - apply serialization_capacity;[exact HQ|eapply transitive;[exact (source_bound G N L C)|exact HD]].
 - eapply ArithmeticPolynomialWorkerScope.replacement;
   [exact (ArithmeticBoundedWorkerSetup.source_conditions G (worker N L a) HM)|
    exact (ArithmeticBoundedWorkerSetup.scope_model G (worker N L a) HM)|apply reflexive|exact HW|exact HE].
Defined.
End ArithmeticSupportedLiftInstances.
Print Assumptions ArithmeticSupportedLiftInstances.scope_capacity.
Print Assumptions ArithmeticSupportedLiftInstances.declaration_code.
