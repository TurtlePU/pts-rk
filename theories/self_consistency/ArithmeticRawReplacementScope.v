(** Recover original output Scope for any actual raw replacement, by constructed totality and proved functionality. No separate scope-preservation induction or same-carrier closure premise is added. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotality ArithmeticRawReplacementFunctionality.
Module ArithmeticRawReplacementScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.ArithmeticRawReplacementTotalSyntax.
Definition value_scope G P n E t v w (HM:derives G (conditions P))
 (HF:derives G (output P n E t v)) (HG:derives G (output P n E t w))
 (HS:derives G (scoped P n w)) : derives G (scoped P n v).
Proof.
 pose proof (ArithmeticRawReplacementFunctionality.replacement_unique G (bound P) (bound P) (syntax_table P) (raw_table P) n E t w v
 (output_model G P HM) (raw_model G P HM) HG HF) as EQ.
 eapply transport;[|exact HS];split;[apply eq_reflexivity|split;[exact EQ|exact tt]].
Defined.
Definition of_certificate G P m n E t v (HM:derives G (conditions P))
 (HF:derives G (output P n E t v)) (HT:derives G (certificate P m n E t)) : derives G (scoped P n v).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite output_rename in PF.
 eapply ex_elim;[exact HT|].
 unfold shift_formula;rewrite scoped_rename.
 eapply value_scope;[relax PM|relax PF| |].
 - eapply and_left;eapply and_right;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
Definition replacement_scope G P n k E t v (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E)) (HT:derives G (source P k t))
 (HF:derives G (output P n E t v)) : derives G (scoped P n v).
Proof. eapply of_certificate;[exact HM|exact HF|exact (ArithmeticRawReplacementTotality.replacement_total G P t n k E HM HE HT)]. Defined.
Definition at_offset G P t n k E d L v (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E)) (HT:derives G (source P (Add k d) t))
 (HR:derives G (represented P d E L)) (HL:derives G (lifted_scoped P (Add n d) (Add k d) L))
 (HF:derives G (output P (Add n d) L t v)) : derives G (scoped P (Add n d) v).
Proof. eapply of_certificate;[exact HM|exact HF|exact (ArithmeticRawReplacementTotality.at_offset G P t n k E d L HM HE HT HR HL)]. Defined.

End ArithmeticRawReplacementScope.
