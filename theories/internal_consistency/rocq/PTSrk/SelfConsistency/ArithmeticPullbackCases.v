(** All seven literal normal-step clauses satisfy the quantitative pullback induction step. Clause equalities transport the original scope, path, step and size certificates; every child guard is extracted from its actual recursive or external premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackInput ArithmeticPullbackInduction ArithmeticPullbackSyntax ArithmeticPullbackAlignment ArithmeticPullbackNode ArithmeticPullbackWeak ArithmeticNormalStepExclusion ArithmeticNormalStepProgram ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticPullbackCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition node_branch G q side B R N H S f g K D Q U V L E h k X Y Z n t j u v z
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HP:derives G (before (ArithmeticPullbackInduction.property B R S X (f 22) Y (k 6)) u))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t j u v z)) :
 branch (ArithmeticNormalStepExclusion.node_rule q side) G B N (Succ B) X (Succ B)
 (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;u;v]) (ArithmeticPullbackSyntax.result B Y (k 6) n t u v z j).
Proof.
 pose proof (push 4 B G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 4 B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,ArithmeticPullbackInduction.property_rename in PHP.
 pose proof (push 4 B G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackInput.inputs_rename in PHI.

 unfold branch;rewrite ArithmeticNormalStepExclusion.node_size;unfold raise;rewrite ArithmeticPullbackSyntax.result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) X (Succ B) Context (ArithmeticNormalStepExclusion.node_arguments q side) [n;u;v] 0 (ArithmeticNormalStepExclusion.node_head q side) (here _ _)) as EN;
 pose proof (argument C (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) X (Succ B) Context (ArithmeticNormalStepExclusion.node_arguments q side) [n;u;v] 1 (ArithmeticNormalStepExclusion.node_head q side) (here _ _)) as EU;
 pose proof (argument C (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) X (Succ B) Context (ArithmeticNormalStepExclusion.node_arguments q side) [n;u;v] 2 (ArithmeticNormalStepExclusion.node_head q side) (here _ _)) as EV;
 pose proof (recursive_premise C (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) X (Succ B) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;u;v]) 0 Context [ArithmeticNormalStepExclusion.child_context q side;ArithmeticNormalStepExclusion.child side;Var 3] ltac:(destruct side,q;cbn;lia) ltac:(destruct side,q;reflexivity) (here _ _)) as HS
 end.
 rewrite ArithmeticNormalStepExclusion.node_size in EN,EU,EV,HS;cbn [ArithmeticNormalStepExclusion.node_arguments nth] in EN,EU,EV.
 eapply ArithmeticPullbackAlignment.result;[exact EN|exact EU|exact EV|].
 eapply (ArithmeticPullbackNode.transport _ q side (up 4 B) (up 4 R) (up 4 N) (up 4 H) (up 4 S) (fun z=>up 4 (f z)) (fun z=>up 4 (g z)) (up 4 K) (up 4 D) (up 4 Q) (up 4 U) (up 4 V) (up 4 L) (up 4 E) (fun z=>up 4 (h z)) (fun z=>up 4 (k z)) (up 4 X) (up 4 Y) (up 4 Z) (Var 0) (up 4 t) (up 4 j) (Var 1) (Var 2) (Var 3) (up 4 z));[apply under;exact PHM| | |exact HS|].
 - eapply restrict;[apply under;exact PHP|eapply right_equality;[exact EU|apply reflexive]].
 - eapply ArithmeticPullbackAlignment.inputs;[apply symmetry;exact EN|apply symmetry;exact EU|apply symmetry;exact EV|apply under;exact PHI].
 - destruct side.
   + destruct q;[apply eq_reflexivity|apply eq_reflexivity|].
     match goal with |-derives ?C _=>pose proof (recursive_premise C (ArithmeticNormalStepProgram.left_rule AppNode) N (Succ B) X (Succ B) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;u;v]) 1 (ArithmeticNormalStepProgram.slot ArithmeticNormalStepProgram.NonLambda) [Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HG end;exact HG.
   + match goal with |-derives ?C _=>pose proof (external_premise C (ArithmeticNormalStepProgram.right_rule q) N (Succ B) X (Succ B) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;u;v]) 0 (ArithmeticNormalizedProgram.slot (ArithmeticReadbackImageSyntax.normal_op (ArithmeticReadbackNodeCases.first_normal q))) [Var 0;Var 1] ltac:(destruct q;cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as HG end.
     rewrite ArithmeticNormalStepProgram.right_size in HG;exact HG.
Defined.
Definition weak_branch G B R N H S f g K D Q U V L E h k X Y Z n t j u v z
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HP:derives G (before (ArithmeticPullbackInduction.property B R S X (f 22) Y (k 6)) u))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t j u v z)) :
 branch ArithmeticNormalStepProgram.weak_rule G B N (Succ B) X (Succ B)
 (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;u;v]) (ArithmeticPullbackSyntax.result B Y (k 6) n t u v z j).
Proof.
 pose proof (push 4 B G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 4 B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,ArithmeticPullbackInduction.property_rename in PHP.
 pose proof (push 4 B G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackInput.inputs_rename in PHI.

 unfold branch;rewrite ArithmeticNormalStepProgram.weak_size;unfold raise;rewrite ArithmeticPullbackSyntax.result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticNormalStepProgram.weak_rule N (Succ B) X (Succ B) Context [Var 0;Var 1;Var 3] [n;u;v] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticNormalStepProgram.weak_rule N (Succ B) X (Succ B) Context [Var 0;Var 1;Var 3] [n;u;v] 1 eq_refl (here _ _)) as EU;
 pose proof (argument C ArithmeticNormalStepProgram.weak_rule N (Succ B) X (Succ B) Context [Var 0;Var 1;Var 3] [n;u;v] 2 eq_refl (here _ _)) as EV;
 pose proof (external_premise C ArithmeticNormalStepProgram.weak_rule N (Succ B) X (Succ B) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;u;v]) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HW
 end.
 cbn [nth] in EN,EU,EV.
 eapply (ArithmeticPullbackWeak.transport _ (up 4 B) (up 4 R) (up 4 N) (up 4 H) (up 4 S) (fun z=>up 4 (f z)) (fun z=>up 4 (g z)) (up 4 K) (up 4 D) (up 4 Q) (up 4 U) (up 4 V) (up 4 L) (up 4 E) (fun z=>up 4 (h z)) (fun z=>up 4 (k z)) (up 4 X) (up 4 Y) (up 4 Z) (up 4 n) (up 4 t) (up 4 j) (up 4 u) (up 4 v) (up 4 z) (Var 2));[apply under;exact PHM|apply under;exact PHP|apply under;exact PHI|].
 eapply ArithmeticFactTransport.transport;[|exact HW];split;[exact EN|split;[exact EU|split;[apply eq_reflexivity|split;[exact EV|exact tt]]]].
Defined.

End ArithmeticPullbackCases.
