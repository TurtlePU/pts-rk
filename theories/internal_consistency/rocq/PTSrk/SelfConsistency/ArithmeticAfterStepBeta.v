(** Promote the proved beta bound to the structural size of the whole original redex. Both node decompositions are obtained from the actual counting model; no size or substitution witness is invented. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticAfterStepSyntax ArithmeticConstructedContractInput ArithmeticConstructedContractValues ArithmeticStandardContractSyntax ArithmeticStandardBetaContract ArithmeticStandardExtensionSetup ArithmeticCountedModelSyntax ArithmeticCountedModelBounds ArithmeticTermNodesViews ArithmeticTermNodesProgram ArithmeticStandardExtensionBudget ArithmeticBetaPrefix.
Module ArithmeticAfterStepBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticStandardExtensionSetup.ArithmeticStandardExtensionSetup ArithmeticConstructedContractInput.ArithmeticConstructedContractInput ArithmeticAfterStepSyntax.ArithmeticAfterStepSyntax.

Definition first G V T p a b i j (HP:derives G (ArithmeticTermNodesViews.point V T p a b i j)) : derives G (Le i p).
Proof. eapply right_equality;[apply symmetry;eapply and_left;exact HP|apply ArithmeticStandardExtensionBudget.parent_left]. Defined.
Definition second G V T p a b i j (HP:derives G (ArithmeticTermNodesViews.point V T p a b i j)) : derives G (Le j p).
Proof. eapply right_equality;[apply symmetry;eapply and_left;exact HP|apply ArithmeticStandardExtensionBudget.parent_right]. Defined.
Definition with_counts G B R N H S f g n start j A c v b p l w y z
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs B R N H S n start j A c v b))
 (HP:derives G (ArithmeticTermNodesViews.point (nodes B) (f 22) p (binary TLam A c) v l w))
 (HL:derives G (ArithmeticTermNodesViews.point (nodes B) (f 22) l A c y z)) : derives G (result B (g 6) n start b p j).
Proof.
 eapply (enlarge G B (g 6) n start b z j p j);[eapply transitive;[exact (second G (nodes B) (f 22) l A c y z HL)|exact (first G (nodes B) (f 22) p (binary TLam A c) v l w HP)]|apply reflexive|].
 eapply (ArithmeticStandardBetaContract.fixed G B R N H S f g n start j A c v b z);[exact HM|].
 unfold ArithmeticStandardContractSyntax.inputs.
 apply and_intro;[exact (target_scope G B R N H S n start j A c v b HI)|].
 apply and_intro;[exact (source_path G B R N H S n start j A c v b HI)|].
 apply and_intro;[exact (ArithmeticConstructedContractValues.substitution G B R N H S n start j A c v b f g HI (counted G B R N H S f g HM) (extension G B R N H S f g HM))|eapply and_right;eapply and_right;exact HL].
Defined.
Definition with_outer G B R N H S f g n start j A c v b p l w
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs B R N H S n start j A c v b))
 (HP:derives G (ArithmeticTermNodesViews.point (nodes B) (f 22) p (binary TLam A c) v l w)) : derives G (result B (g 6) n start b p j).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G LamNode (nodes B) (f 22) A c l (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) (counted G B R N H S f g HM)) (and_left _ _ _ (and_right _ _ _ HP))) as V.
 pose proof (push 2 (nodes B) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 2 (nodes B) G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (push 2 (nodes B) G _ HP) as PP;unfold raise in PP;rewrite ArithmeticTermNodesViews.point_rename,nodes_rename,binary_rename in PP.
 unfold ArithmeticTermNodesViews.view in V.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 unfold raise;rewrite result_rename.
 eapply (with_counts _ (up 2 B) (up 2 R) (up 2 N) (up 2 H) (up 2 S) (fun k=>up 2 (f k)) (fun k=>up 2 (g k)) (up 2 n) (up 2 start) (up 2 j) (up 2 A) (up 2 c) (up 2 v) (up 2 b) (up 2 p) (up 2 l) (up 2 w) (Var 1) (Var 0));[apply under;exact PM|apply under;exact PI|apply under;exact PP|].
 unfold up;rewrite <-nodes_rename;apply here.
Defined.
Definition contract G B R N H S f g n start j A c v b p
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs B R N H S n start j A c v b))
 (HP:derives G (ArithmeticTermNodesProgram.fact (nodes B) (f 22) (ArithmeticBetaPrefix.redex A c v) p)) : derives G (result B (g 6) n start b p j).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G AppNode (nodes B) (f 22) (binary TLam A c) v p (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) (counted G B R N H S f g HM)) HP) as V.
 pose proof (push 2 (nodes B) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 2 (nodes B) G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 unfold ArithmeticTermNodesViews.view in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 unfold raise;rewrite result_rename.
 eapply (with_outer _ (up 2 B) (up 2 R) (up 2 N) (up 2 H) (up 2 S) (fun k=>up 2 (f k)) (fun k=>up 2 (g k)) (up 2 n) (up 2 start) (up 2 j) (up 2 A) (up 2 c) (up 2 v) (up 2 b) (up 2 p) (Var 1) (Var 0));[apply under;exact PM|apply under;exact PI|].
 unfold up;rewrite <-nodes_rename,<-binary_rename;apply here.
Defined.

End ArithmeticAfterStepBeta.
