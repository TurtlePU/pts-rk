(** Query capacity and elementary code envelopes for structural node counts. The count is a separate graph field; its numeric-code envelope is used only to construct the bounded graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticTermNodesProgram ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes.
Module ArithmeticTermNodesBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticTreeCodes.ArithmeticTreeCodes.

Definition pair_sum G a b : derives G (Le (Succ (Add a b)) (pair_term a b)).
Proof.
 unfold pair_term;eapply transitive;[|apply extend_right].
 eapply transitive;[|apply ArithmeticPairDeductions.tag_margin].
 apply successor_monotone,ArithmeticPairDeductions.square_lower.
Defined.
Definition binary_sum G tag a b : derives G (Le (Succ (Add a b)) (binary tag a b)).
Proof. eapply transitive;[apply pair_sum|apply forget_successor,ArithmeticPairDeductions.right_bound]. Defined.
Definition leaf_positive G tag a : derives G (Le (Succ Zero) (unary tag a)).
Proof. eapply transitive;[apply successor_monotone,ArithmeticOrderDeductions.zero|apply ArithmeticPairDeductions.right_bound]. Defined.
Definition limit W:=ArithmeticTermNodesProgram.query W W.
Lemma limit_rename W f : rename_term f (limit W)=limit (rename_term f W).
Proof. unfold limit,ArithmeticTermNodesProgram.query;rewrite invoke_rename;reflexivity. Qed.
Lemma limit_subst W f : subst_term f (limit W)=limit (subst_term f W).
Proof. unfold limit,ArithmeticTermNodesProgram.query;rewrite invoke_subst;reflexivity. Qed.
Definition query_bound G W V t s (HC:derives G (Le (limit W) V))
 (HT:derives G (Le t W)) (HS:derives G (Le s t)) :
 derives G (Le (ArithmeticTermNodesProgram.query t s) V).
Proof.
 eapply transitive;[|exact HC];apply pair_monotone;[apply reflexive|].
 apply pair_monotone;[exact HT|apply pair_monotone;[eapply transitive;[exact HS|exact HT]|apply reflexive]].
Defined.
Definition transport G V H t s u r (ET:derives G (Eq t u)) (ES:derives G (Eq s r))
 (HF:derives G (ArithmeticTermNodesProgram.fact V H t s)) : derives G (ArithmeticTermNodesProgram.fact V H u r).
Proof. eapply ArithmeticFactTransport.transport;[|exact HF];split;[exact ET|split;[exact ES|exact tt]]. Defined.

End ArithmeticTermNodesBounds.
