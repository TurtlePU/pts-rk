(** Discharge all six original annotated congruence cases from the bounded induction hypothesis on the strictly smaller changed source child. Both node counts, both old Standard children and original scopes are reconstructed from actual parent facts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticAfterStepNodeSyntax ArithmeticAfterStepSyntax ArithmeticStandardCongruence ArithmeticStandardCongruenceSyntax ArithmeticStandardExtensionSetup ArithmeticCountedModelSyntax ArithmeticCountedModelBounds ArithmeticScopeViews ArithmeticTermNodesViews ArithmeticTermNodesProgram ArithmeticTermNodesPositive ArithmeticStandardViews ArithmeticStandardExtensionBudget.
Module ArithmeticAfterStepNode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticStandardExtensionSetup.ArithmeticStandardExtensionSetup ArithmeticAfterStepNodeSyntax.ArithmeticAfterStepNodeSyntax.

Definition with_views G q side B R N H S f g Q n start j a b x p aa bb h i k za zb
 (HM:derives G (models B R N H S f g))
 (HP:derives G (before (ArithmeticAfterStepSyntax.property B R S Q (f 22) (g 6)) (binary (tag q) a b)))
 (HI:derives G (inputs q side B R S Q (f 22) n start j a b x p))
 (HC:derives G (ArithmeticTermNodesViews.point (nodes B) (f 22) p a b za zb))
 (HV:derives G (ArithmeticStandardViews.point q B S B H n start j a b aa bb h i k)) : derives G (result q side B (g 6) n start j a b x p).
Proof.
 pose proof (ArithmeticScopeViews.node_children G q B R n a b (original G B R N H S f g HM) (scope G q side B R S Q (f 22) n start j a b x p HI)) as SC.
 pose proof (and_left _ _ _ HC) as EC.
 assert (BA:derives G (ArithmeticStandardCongruenceSyntax.inputs q side B H S n start j a b aa bb h i k p (ArithmeticStandardCongruenceSyntax.child_count side za zb) x)).
 { unfold ArithmeticStandardCongruenceSyntax.inputs.
   apply and_intro;[exact HV|].
   apply and_intro;[exact (ArithmeticTermNodesPositive.positive G (nodes B) (f 22) (binary (tag q) a b) p (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) (counted G B R N H S f g HM)) (size G q side B R S Q (f 22) n start j a b x p HI))|].
   apply and_intro.
   - eapply right_equality;[apply symmetry;exact EC|destruct side;[apply ArithmeticStandardExtensionBudget.parent_left|apply ArithmeticStandardExtensionBudget.parent_right]].
   - apply and_intro;[apply reflects;exact (field_bound G (f 22) (Succ (nodes B)) Context [binary (tag q) a b;p] 1 (size G q side B R S Q (f 22) n start j a b x p HI))|].
     apply and_intro;[apply reflects;exact (field_bound G S (Succ B) Context [n;start;j;binary (tag q) a b] 2 (source G q side B R S Q (f 22) n start j a b x p HI))|exact (output_bound G q side B R S Q (f 22) n start j a b x p HI)].
 }
 eapply (ArithmeticStandardCongruence.combine G q side B R N H S f g n start j a b aa bb h i k p (ArithmeticStandardCongruenceSyntax.child_count side za zb) x);[exact HM|exact BA|].
 unfold ArithmeticStandardCongruenceSyntax.recursive.
 eapply (ArithmeticAfterStepSyntax.use_at _ B R S Q (f 22) (g 6) (ArithmeticStandardCongruenceSyntax.child side a b)).
 - eapply ArithmeticAfterStepSyntax.prior_value;[exact HP|destruct side;[apply first_bound|apply second_bound]].
 - destruct side;[eapply and_left|eapply and_right];exact SC.
 - exact (step G q side B R S Q (f 22) n start j a b x p HI).
 - destruct side;[eapply and_left;eapply and_right|eapply and_left;eapply and_right;eapply and_right];exact HV.
 - destruct side;[eapply and_left;eapply and_right|eapply and_right;eapply and_right];exact HC.
Defined.
Definition with_counts G q side B R N H S f g Q n start j a b x p za zb
 (HM:derives G (models B R N H S f g))
 (HP:derives G (before (ArithmeticAfterStepSyntax.property B R S Q (f 22) (g 6)) (binary (tag q) a b)))
 (HI:derives G (inputs q side B R S Q (f 22) n start j a b x p))
 (HC:derives G (ArithmeticTermNodesViews.point (nodes B) (f 22) p a b za zb)) : derives G (result q side B (g 6) n start j a b x p).
Proof.
 pose proof (ArithmeticStandardViews.node_view G q B S B H n start j a b (standard G B R N H S f g HM) (source G q side B R S Q (f 22) n start j a b x p HI)) as V.
 pose proof (push 5 B G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 5 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,ArithmeticAfterStepSyntax.property_rename,binary_rename in PP.
 pose proof (push 5 B G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (push 5 B G _ HC) as PC;unfold raise in PC;rewrite ArithmeticTermNodesViews.point_rename,nodes_rename in PC.
 unfold ArithmeticStandardViews.view in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 unfold raise;rewrite result_rename.
 eapply (with_views _ q side (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun k=>up 5 (f k)) (fun k=>up 5 (g k)) (up 5 Q) (up 5 n) (up 5 start) (up 5 j) (up 5 a) (up 5 b) (up 5 x) (up 5 p) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) (up 5 za) (up 5 zb));[apply under;exact PM|apply under;exact PP|apply under;exact PI|apply under;exact PC|apply here].
Defined.
Definition node G q side B R N H S f g Q n start j a b x p
 (HM:derives G (models B R N H S f g))
 (HP:derives G (before (ArithmeticAfterStepSyntax.property B R S Q (f 22) (g 6)) (binary (tag q) a b)))
 (HI:derives G (inputs q side B R S Q (f 22) n start j a b x p)) : derives G (result q side B (g 6) n start j a b x p).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G q (nodes B) (f 22) a b p (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) (counted G B R N H S f g HM)) (size G q side B R S Q (f 22) n start j a b x p HI)) as V.
 pose proof (push 2 (nodes B) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 2 (nodes B) G _ HP) as PP;unfold raise in PP;rewrite before_rename,ArithmeticAfterStepSyntax.property_rename,binary_rename in PP.
 pose proof (push 2 (nodes B) G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 unfold ArithmeticTermNodesViews.view in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 unfold raise;rewrite result_rename.
 eapply (with_counts _ q side (up 2 B) (up 2 R) (up 2 N) (up 2 H) (up 2 S) (fun k=>up 2 (f k)) (fun k=>up 2 (g k)) (up 2 Q) (up 2 n) (up 2 start) (up 2 j) (up 2 a) (up 2 b) (up 2 x) (up 2 p) (Var 1) (Var 0));[apply under;exact PM|apply under;exact PP|apply under;exact PI|].
 unfold up;rewrite <-nodes_rename;apply here.
Defined.

End ArithmeticAfterStepNode.
