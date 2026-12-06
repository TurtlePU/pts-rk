(** Both literal WeakTarget clauses imply quantitative pullback. Beta extracts the actual original substitution; function position constructs the smaller normal step and application guard in the original input carrier before using target-code induction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackInput ArithmeticPullbackInduction ArithmeticPullbackSyntax ArithmeticPullbackAlignment ArithmeticPullbackBeta ArithmeticPullbackNode ArithmeticStandardExtensionSetup ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalStepProgram ArithmeticBetaPrefix ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticPullbackWeak.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition beta_branch G B R N H S f g K D Q U V L E h k X Y Z n t j u v z d
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HP:derives G (before (ArithmeticPullbackInduction.property B R S X (f 22) Y (k 6)) u))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t j u v z)) :
 branch ArithmeticNormalizedProgram.target_beta G B R (Succ B) N (Succ B) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;u;d;v]) (ArithmeticPullbackSyntax.result B Y (k 6) n t u v z j).
Proof.
 pose proof (push 7 B G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 7 B G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackInput.inputs_rename in PHI.
 unfold branch,raise;rewrite ArithmeticPullbackSyntax.result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticNormalizedProgram.target_beta R (Succ B) N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;u;d;v] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticNormalizedProgram.target_beta R (Succ B) N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;u;d;v] 1 eq_refl (here _ _)) as EU;
 pose proof (argument C ArithmeticNormalizedProgram.target_beta R (Succ B) N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;u;d;v] 3 eq_refl (here _ _)) as EV;
 pose proof (external_premise C ArithmeticNormalizedProgram.target_beta R (Succ B) N (Succ B) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;u;d;v]) 3 Substitute [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HS
 end.
 cbn [nth] in EN,EU,EV.
 eapply ArithmeticPullbackAlignment.result;[exact EN|exact EU|exact EV|].
 eapply (ArithmeticPullbackBeta.transport _ (up 7 B) (up 7 R) (up 7 N) (up 7 H) (up 7 S) (fun z=>up 7 (f z)) (fun z=>up 7 (g z)) (up 7 K) (up 7 D) (up 7 Q) (up 7 U) (up 7 V) (up 7 L) (up 7 E) (fun z=>up 7 (h z)) (fun z=>up 7 (k z)) (up 7 X) (up 7 Y) (up 7 Z) (Var 0) (up 7 t) (up 7 j) (Var 1) (Var 2) (Var 3) (Var 6) (up 7 z));[apply under;exact PHM| |exact HS].
 eapply ArithmeticPullbackAlignment.inputs;[apply symmetry;exact EN|apply symmetry;exact EU|apply symmetry;exact EV|apply under;exact PHI].
Defined.
Definition function_branch G B R N H S f g K D Q U V L E h k X Y Z n t j u v z d
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HP:derives G (before (ArithmeticPullbackInduction.property B R S X (f 22) Y (k 6)) u))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t j u v z)) :
 branch ArithmeticNormalizedProgram.target_function G B R (Succ B) N (Succ B) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;u;d;v]) (ArithmeticPullbackSyntax.result B Y (k 6) n t u v z j).
Proof.
 pose proof (push 5 B G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 5 B G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackInput.inputs_rename in PHI.
 pose proof (push 5 B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,ArithmeticPullbackInduction.property_rename in PHP.
 unfold branch,raise;rewrite ArithmeticPullbackSyntax.result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticNormalizedProgram.target_function R (Succ B) N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;u;d;v] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticNormalizedProgram.target_function R (Succ B) N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;u;d;v] 1 eq_refl (here _ _)) as EU;
 pose proof (argument C ArithmeticNormalizedProgram.target_function R (Succ B) N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;u;d;v] 3 eq_refl (here _ _)) as EV;
 pose proof (recursive_premise C ArithmeticNormalizedProgram.target_function R (Succ B) N (Succ B) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;u;d;v]) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HW
 end.
 cbn [nth] in EN,EU,EV.
 eapply ArithmeticPullbackAlignment.result;[exact EN|exact EU|exact EV|].
 eapply (ArithmeticPullbackNode.transport _ AppNode true (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun z=>up 5 (f z)) (fun z=>up 5 (g z)) (up 5 K) (up 5 D) (up 5 Q) (up 5 U) (up 5 V) (up 5 L) (up 5 E) (fun z=>up 5 (h z)) (fun z=>up 5 (k z)) (up 5 X) (up 5 Y) (up 5 Z) (Var 0) (up 5 t) (up 5 j) (Var 1) (Var 2) (Var 4) (up 5 z));[apply under;exact PHM| | | |].
 - eapply restrict;[apply under;exact PHP|eapply right_equality;[exact EU|apply reflexive]].
 - eapply ArithmeticPullbackAlignment.inputs;[apply symmetry;exact EN|apply symmetry;exact EU|apply symmetry;exact EV|apply under;exact PHI].
 - eapply ArithmeticPullbackAlignment.weak_step;[exact (input_step _ (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun z=>up 5 (f z)) (fun z=>up 5 (g z)) (up 5 K) (up 5 D) (up 5 Q) (up 5 U) (up 5 V) (up 5 L) (up 5 E) (fun z=>up 5 (h z)) (fun z=>up 5 (k z)) (up 5 X) (up 5 Y) (up 5 Z) (under _ _ _ PHM))|exact HW].
 - eapply ArithmeticPullbackAlignment.weak_guard;[exact (ArithmeticStandardExtensionSetup.normal _ (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun z=>up 5 (f z)) (fun z=>up 5 (g z)) (small _ (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun z=>up 5 (f z)) (fun z=>up 5 (g z)) (up 5 K) (up 5 D) (up 5 Q) (up 5 U) (up 5 V) (up 5 L) (up 5 E) (fun z=>up 5 (h z)) (fun z=>up 5 (k z)) (up 5 X) (up 5 Y) (up 5 Z) (under _ _ _ PHM)))|exact (input_step _ (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun z=>up 5 (f z)) (fun z=>up 5 (g z)) (up 5 K) (up 5 D) (up 5 Q) (up 5 U) (up 5 V) (up 5 L) (up 5 E) (fun z=>up 5 (h z)) (fun z=>up 5 (k z)) (up 5 X) (up 5 Y) (up 5 Z) (under _ _ _ PHM))|exact HW].
Defined.
Definition transport G B R N H S f g K D Q U V L E h k X Y Z n t j u v z d
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HP:derives G (before (ArithmeticPullbackInduction.property B R S X (f 22) Y (k 6)) u))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t j u v z))
 (HW:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;u;d;v])) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t u v z j).
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact (ArithmeticStandardExtensionSetup.normal G B R N H S f g (small G B R N H S f g K D Q U V L E h k X Y Z HM))|exact HW].
 split;[exact (beta_branch G B R N H S f g K D Q U V L E h k X Y Z n t j u v z d HM HP HI)|split;[exact (function_branch G B R N H S f g K D Q U V L E h k X Y Z n t j u v z d HM HP HI)|exact tt]].
Defined.

End ArithmeticPullbackWeak.
