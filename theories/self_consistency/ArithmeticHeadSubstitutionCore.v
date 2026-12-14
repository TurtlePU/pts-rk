(** One counted-head successor constructs its actual intermediate substitution, transports the weak step and applies the prior count. Every model is unchanged across recursion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadSubstitutionSetup ArithmeticHeadSubstitutionOperations ArithmeticHeadSubstitutionSyntax ArithmeticHeadSubstitutionBounds ArithmeticHeadPathProgram.
Module ArithmeticHeadSubstitutionCore.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHeadSubstitutionSetup.ArithmeticHeadSubstitutionSetup ArithmeticHeadSubstitutionOperations.ArithmeticHeadSubstitutionOperations ArithmeticHeadSubstitutionSyntax.ArithmeticHeadSubstitutionSyntax ArithmeticHeadSubstitutionBounds.ArithmeticHeadSubstitutionBounds.
Definition with_intermediate G P V H W K n k v t d s j u a b c
 (HM:derives G (conditions P))
 (MT:derives G (ArithmeticHeadPathProgram.model W (out_aux P) (Succ (out_aux_bound P)) K))
 (HC:derives G (Le (limit P V) W))
 (HP:derives G (at_code P V H W K j))
 (HW:derives G (weak_source P n t d s))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H (Succ n) s j u))
 (HK:derives G (Le k n))
 (HV:derives G (scoped P n v))
 (HI:derives G (substituted P k v t a))
 (HO:derives G (substituted P k v u b))
 (HB:derives G (Le (ArithmeticHeadPathProgram.query n a (Succ j) b) W))
 (HJ:derives G (substituted P k v s c)) : derives G (ArithmeticHeadPathProgram.fact W K n a (Succ j) b).
Proof.
 eapply ArithmeticHeadPathProgram.step;[exact MT| | | | |exact HB].
 - exact (use_at G P V H W K j n k v s u c b HP HK HV HF HJ HO).
 - exact (weak_transport G P n k v t d s a c HM HK HV HW HI HJ).
 - exact (weak_cover G P V W n t d s HM HC HW).
 - exact (intermediate_cover G P V W k v s c HC HJ). Defined.
Definition advance G P V H W K n k v t d s j u a b
 (HM:derives G (conditions P))
 (MT:derives G (ArithmeticHeadPathProgram.model W (out_aux P) (Succ (out_aux_bound P)) K))
 (HC:derives G (Le (limit P V) W))
 (HP:derives G (at_code P V H W K j))
 (HW:derives G (weak_source P n t d s))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H (Succ n) s j u))
 (HK:derives G (Le k n))
 (HV:derives G (scoped P n v))
 (HI:derives G (substituted P k v t a))
 (HO:derives G (substituted P k v u b))
 (HB:derives G (Le (ArithmeticHeadPathProgram.query n a (Succ j) b) W)) : derives G (ArithmeticHeadPathProgram.fact W K n a (Succ j) b).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHeadPathProgram.model_rename in PMT;cbn [map rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC;cbn [map rename_term] in PHC.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite at_rename in PHP;cbn [map rename_term] in PHP.
 pose proof (renaming _ _ Datatypes.S HW) as PHW;rewrite weak_source_rename in PHW;cbn [map rename_term] in PHW.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticHeadPathProgram.fact_rename in PHF;cbn [map rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [map rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite scoped_rename in PHV;cbn [map rename_term] in PHV.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite substituted_rename in PHI;cbn [map rename_term] in PHI.
 pose proof (renaming _ _ Datatypes.S HO) as PHO;rewrite substituted_rename in PHO;cbn [map rename_term] in PHO.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;unfold ArithmeticHeadPathProgram.query in PHB;cbn [rename_formula] in PHB;rewrite invoke_rename in PHB;cbn [map rename_term] in PHB.
 eapply ex_elim;[exact (new_substitution G P n k v t d s HM HK HV HW)|].
 unfold shift_formula;rewrite ArithmeticHeadPathProgram.fact_rename;cbn [rename_term].
 eapply (with_intermediate _ (rename_parameters Datatypes.S P));
 [apply under;exact PHM|apply under;exact PMT|apply under;exact PHC|apply under;exact PHP|apply under;exact PHW|apply under;exact PHF|apply under;exact PHK|apply under;exact PHV|apply under;exact PHI|apply under;exact PHO|apply under;exact PHB|eapply and_right;apply here]. Defined.

End ArithmeticHeadSubstitutionCore.
