(** Transfer actual shared lookup/map facts while enlarging both carriers. Construct and hide the intermediate raw least model; no auxiliary model premise escapes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticRawReplacementCarrier ArithmeticSharedEnvironmentAgreement.
Module ArithmeticSharedEnvironmentCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition get_to_raw G J V B C R S H T E i u
 (HJ:derives G (Le J V)) (HB:derives G (Le B C))
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model C S (Succ C)))
 (MH:derives G (ArithmeticHereditaryFacts.model J R (Succ B) H (Succ J)))
 (MT:derives G (ArithmeticRawReplacementProgram.model V S (Succ C) T (Succ V)))
 (HF:derives G (ArithmeticHereditaryFacts.fact H (Succ J) ArithmeticHereditaryProgram.EnvGet [E;i;u])) :
 derives G (ArithmeticRawReplacementProgram.fact T (Succ V) ArithmeticRawReplacementProgram.Get [E;i;u]).
Proof.
 pose proof (renaming _ _ Datatypes.S HJ) as PJ.
 pose proof (renaming _ _ Datatypes.S HB) as PB.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
 pose proof (renaming _ _ Datatypes.S MH) as PH;rewrite ArithmeticHereditaryFacts.model_rename in PH.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticHereditaryFacts.fact_rename in PF;cbn [List.map rename_term] in PF.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G J R (Succ B) (Succ J))|].
 unfold shift_formula;rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [List.map rename_term].
 eapply ArithmeticRawReplacementCarrier.two_model_fact;
 [relax PJ|relax PB|relax PR|relax PS|eapply and_right;apply here|relax PT|].
 eapply (ArithmeticSharedEnvironmentAgreement.get_preserved _ true false);
 [relax PH|eapply and_right;apply here|relax PF].
Defined.
Definition map_to_raw G J V B C R S H T E u
 (HJ:derives G (Le J V)) (HB:derives G (Le B C))
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model C S (Succ C)))
 (MH:derives G (ArithmeticHereditaryFacts.model J R (Succ B) H (Succ J)))
 (MT:derives G (ArithmeticRawReplacementProgram.model V S (Succ C) T (Succ V)))
 (HF:derives G (ArithmeticHereditaryFacts.fact H (Succ J) ArithmeticHereditaryProgram.EnvShift [E;u])) :
 derives G (ArithmeticRawReplacementProgram.fact T (Succ V) ArithmeticRawReplacementProgram.Map [E;u]).
Proof.
 pose proof (renaming _ _ Datatypes.S HJ) as PJ.
 pose proof (renaming _ _ Datatypes.S HB) as PB.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
 pose proof (renaming _ _ Datatypes.S MH) as PH;rewrite ArithmeticHereditaryFacts.model_rename in PH.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticHereditaryFacts.fact_rename in PF;cbn [List.map rename_term] in PF.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G J R (Succ B) (Succ J))|].
 unfold shift_formula;rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [List.map rename_term].
 eapply ArithmeticRawReplacementCarrier.two_model_fact;
 [relax PJ|relax PB|relax PR|relax PS|eapply and_right;apply here|relax PT|].
 eapply (ArithmeticSharedEnvironmentAgreement.map_preserved _ true false);
 [relax PH|eapply and_right;apply here|relax PF].
Defined.

End ArithmeticSharedEnvironmentCarrier.
