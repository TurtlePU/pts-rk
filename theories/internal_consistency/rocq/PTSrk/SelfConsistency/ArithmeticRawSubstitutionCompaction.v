(** Reconstruct any accepted substitution output in the fixed construction model and prove its elementary envelope. Cross-model functionality identifies outputs; no model-restriction assertion is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionTotality ArithmeticSubstitutionCrossModel.
Module ArithmeticRawSubstitutionCompaction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax.
Definition result P k t u:=And (envelope (power P (replacement_context P) t) u) (output P k (replacement P) t u).
Lemma result_rename P k t u f : rename_formula f (result P k t u)=result (rename_parameters f P) (rename_term f k) (rename_term f t) (rename_term f u).
Proof. unfold result;cbn [rename_formula];rewrite envelope_rename,power_rename,output_rename;reflexivity. Qed.
Definition values G P B R k t x u (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (HU:derives G (fact R (Succ B) Substitute [k;replacement P;t;u]))
 (HE:derives G (envelope (power P (replacement_context P) t) x)) (Hfirst:derives G (output P k (replacement P) t x)) : derives G (result P k t u).
Proof.
 pose proof (ArithmeticSubstitutionCrossModel.unique G (target_bound P) (target_table P) B R k (replacement P) t x u (target_model G P HM) MR Hfirst HU) as E.
 apply and_intro.
 - eapply left_equality;[apply addition_left;exact E|exact HE].
 - eapply ArithmeticFactTransport.transport;[|exact Hfirst].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact E|exact tt]]]]. Defined.
Definition compact G P B R k t u (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (HK:derives G (Le k (replacement_context P))) (HS:derives G (source P (replacement_context P) t))
 (HU:derives G (fact R (Succ B) Substitute [k;replacement P;t;u])) : derives G (result P k t u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S HU) as PU;rewrite fact_rename in PU;cbn [map] in PU.
 eapply ex_elim;[exact (ArithmeticRawSubstitutionTotality.substitute_total G P k t HM HK HS)|].
 unfold shift_formula;rewrite result_rename.
 eapply values;[relax PM|relax PR|relax PU|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here]. Defined.

End ArithmeticRawSubstitutionCompaction.
