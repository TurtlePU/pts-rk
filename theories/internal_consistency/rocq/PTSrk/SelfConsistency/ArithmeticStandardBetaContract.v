(** Quantitative beta contraction from an original Standard target redex. Both Standard constructor views, discarded annotation scope, positive structural count and all intermediate operations are derived in EA. The fixed output bound is one plus nodes(body) times the original count. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardContractSyntax ArithmeticStandardExtensionSetup ArithmeticStandardExtensionBounds ArithmeticStandardViews ArithmeticStandardBetaInput ArithmeticStandardBetaTransport ArithmeticStandardExtensionBudget ArithmeticStandardBoundedPrefix ArithmeticTermNodesPositive ArithmeticTermNodesProgram ArithmeticCountedModelSyntax ArithmeticCountedModelBounds ArithmeticCountedSubstitutionModels ArithmeticModelCarrier ArithmeticScopeViews ArithmeticBetaPrefix ArithmeticStandardProgram.
Module ArithmeticStandardBetaContract.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticStandardExtensionBounds.ArithmeticStandardExtensionBounds ArithmeticStandardExtensionSetup.ArithmeticStandardExtensionSetup ArithmeticStandardContractSyntax.ArithmeticStandardContractSyntax.

Definition raw_scope G B R N H S f g n t
 (HM:derives G (models B R N H S f g)) (HS:derives G (fact R (Succ B) Scope [n;t])) : derives G (fact (f 0) (Succ (raw B)) Scope [n;t]).
Proof. exact (ArithmeticModelCarrier.original_fact G B (raw B) R (f 0) Scope [n;t] (raw_source G B) (original G B R N H S f g HM) (ArithmeticCountedModelSyntax.model_at G B f 0 ltac:(lia) (counted G B R N H S f g HM)) HS). Defined.
Definition target_scopes G B R N H S f g n t j A c v b z
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs B R S f n t j A c v b z)) : derives G
 (And (fact (f 0) (Succ (raw B)) Scope [n;A]) (And (fact (f 0) (Succ (raw B)) Scope [Succ n;c]) (fact (f 0) (Succ (raw B)) Scope [n;v]))).
Proof.
 pose proof (raw_scope G B R N H S f g n (ArithmeticBetaPrefix.redex A c v) HM (target_scope G B R S f n t j A c v b z HI)) as HS.
 pose proof (ArithmeticCountedModelSyntax.model_at G B f 0 ltac:(lia) (counted G B R N H S f g HM)) as MR.
 pose proof (ArithmeticScopeViews.node_children G AppNode (raw B) (f 0) n (binary TLam A c) v MR HS) as AC.
 pose proof (ArithmeticScopeViews.node_children G LamNode (raw B) (f 0) n A c MR (and_left _ _ _ AC)) as LC.
 apply and_intro;[eapply and_left;exact LC|apply and_intro;[eapply and_right;exact LC|eapply and_right;exact AC]].
Defined.
Definition with_views G B R N H S f g n t j A c v b z funterm arg h jf l ann body hf d i
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs B R S f n t j A c v b z))
 (HO:derives G (ArithmeticStandardViews.point AppNode B S B H n t j (binary TLam A c) v funterm arg h jf l))
 (HF:derives G (ArithmeticStandardViews.point LamNode B S B H n funterm jf A c ann body hf d i)) :
 derives G (result B g n t b z j).
Proof.
 pose proof (target_scopes G B R N H S f g n t j A c v b z HM HI) as SC.
 pose proof (and_left _ _ _ HO) as EJ;pose proof (and_left _ _ _ HF) as EF.
 pose proof (and_left _ _ _ (and_right _ _ _ HF)) as PA.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HF))) as PB.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HO))) as PU.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HO))) as H0.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HF))) as H1.
 assert (BA:derives G (ArithmeticStandardBetaInput.inputs B H S f n t funterm ann body arg c v h hf i l z b)).
 { unfold ArithmeticStandardBetaInput.inputs.
   apply and_intro;[exact (ArithmeticCountedSubstitutionModels.source_scope G (instance B R N H S f g) n ann d A (counted_ready G B R N H S f g HM) PA (and_left _ _ _ SC))|].
   apply and_intro;[eapply and_left;eapply and_right;exact SC|].
   apply and_intro;[eapply and_right;eapply and_right;exact SC|].
   apply and_intro;[exact PB|apply and_intro;[exact PU|apply and_intro;[exact H0|apply and_intro;[exact H1|apply and_intro]]]].
   - exact (target_nodes G B R S f n t j A c v b z HI).
   - exact (target_substitution G B R S f n t j A c v b z HI).
 }
 unfold result;eapply ArithmeticStandardBoundedPrefix.enlarge;[|exact (ArithmeticStandardBetaTransport.fixed G B R N H S f g n t funterm ann body arg c v h hf i l z b HM BA)].
 eapply transitive.
 - exact (ArithmeticStandardExtensionBudget.beta G h hf d i l z (ArithmeticTermNodesPositive.positive G (nodes B) (f 22) c z (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) (counted G B R N H S f g HM)) (target_nodes G B R S f n t j A c v b z HI))).
 - apply ArithmeticStandardExtensionBudget.one_step_monotone;[apply reflexive|].
   eapply right_equality;[apply symmetry;exact EJ|].
   unfold ArithmeticStandardExtensionBudget.original_count;apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.left_monotone.
   eapply right_equality;[apply symmetry;exact EF|apply reflexive].
Defined.
Definition with_outer G B R N H S f g n t j A c v b z funterm arg h jf l
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs B R S f n t j A c v b z))
 (HO:derives G (ArithmeticStandardViews.point AppNode B S B H n t j (binary TLam A c) v funterm arg h jf l)) :
 derives G (result B g n t b z j).
Proof.
 pose proof (ArithmeticStandardViews.node_view G LamNode B S B H n funterm jf A c (standard G B R N H S f g HM) (and_left _ _ _ (and_right _ _ _ HO))) as V.
 pose proof (push 5 B G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 5 B G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (push 5 B G _ HO) as PO;unfold raise in PO;rewrite ArithmeticStandardViews.point_rename,binary_rename in PO.
 unfold ArithmeticStandardViews.view in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 unfold raise;rewrite result_rename.
 eapply (with_views _ (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun k=>up 5 (f k)) (fun k=>up 5 (g k)) (up 5 n) (up 5 t) (up 5 j) (up 5 A) (up 5 c) (up 5 v) (up 5 b) (up 5 z) (up 5 funterm) (up 5 arg) (up 5 h) (up 5 jf) (up 5 l) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PM|apply under;exact PI|apply under;exact PO|apply here].
Defined.
Definition fixed G B R N H S f g n t j A c v b z
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs B R S f n t j A c v b z)) :
 derives G (result B g n t b z j).
Proof.
 pose proof (ArithmeticStandardViews.node_view G AppNode B S B H n t j (binary TLam A c) v (standard G B R N H S f g HM) (source_path G B R S f n t j A c v b z HI)) as V.
 pose proof (push 5 B G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 5 B G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 unfold ArithmeticStandardViews.view in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 unfold raise;rewrite result_rename.
 eapply (with_outer _ (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun k=>up 5 (f k)) (fun k=>up 5 (g k)) (up 5 n) (up 5 t) (up 5 j) (up 5 A) (up 5 c) (up 5 v) (up 5 b) (up 5 z) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PM|apply under;exact PI|].
 unfold up;rewrite <-binary_rename;apply here.
Defined.

End ArithmeticStandardBetaContract.
