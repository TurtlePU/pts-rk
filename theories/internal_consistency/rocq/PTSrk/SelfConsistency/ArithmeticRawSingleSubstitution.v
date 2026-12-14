(** Fixed actual models for agreement of raw replacement with ORIGINAL single substitution. No agreement or operation law is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticEnvironmentInsertionProgram ArithmeticInsertionShiftSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticElementaryIdentityExport ArithmeticVariableListBounds ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSetup ArithmeticModelCarrier ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupTotalSyntax ArithmeticVariableLookup ArithmeticEnvironmentLookupFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleOperations.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleModels ArithmeticRawSingleModelSyntax ArithmeticExistingRawSubstitution ArithmeticSubstitutionModelRecovery ArithmeticScopeModelRecovery ArithmeticOriginalModelExistence.
Module ArithmeticRawSingleSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticWitnessAssignments.ArithmeticWitnessAssignments.
Import ArithmeticRawSingleSetup.ArithmeticRawSingleSetup.
Import ArithmeticRawSingleOperations.ArithmeticRawSingleOperations.
Definition with_small G W R D S n u t
 (MR:derives G (model W R (Succ W)))
 (MS:derives G (model (ArithmeticSubstitutionModelRecovery.syntax_limit D) S (Succ (ArithmeticSubstitutionModelRecovery.syntax_limit D))))
 (HC:derives G (Le (ArithmeticSubstitutionModelRecovery.size D) W))
 (HS:derives G (fact R (Succ W) Scope [Succ n;t]))
 (HU:derives G (fact R (Succ W) Scope [n;u]))
 (BN:derives G (Le n D)) (BT:derives G (Le t D)) (BU:derives G (Le u D)) :
 derives G (ArithmeticExistingRawSubstitution.result W R Zero u t).
Proof.
 eapply ArithmeticExistingRawSubstitution.construct;[exact MS|exact MR|exact HC| | |apply ArithmeticOrderDeductions.zero].
 - eapply ArithmeticScopeModelRecovery.from_fields;
   [exact MR|exact MS|apply reflexive|exact HU|apply successor_right;exact BN|apply successor_right;exact BU].
 - eapply ArithmeticScopeModelRecovery.from_fields;
   [exact MR|exact MS|apply reflexive|exact HS|apply successor_monotone;exact BN|apply successor_right;exact BT].
Defined.
Definition original_exists G W R D n u t
 (MR:derives G (model W R (Succ W)))
 (HC:derives G (Le (ArithmeticSubstitutionModelRecovery.size D) W))
 (HS:derives G (fact R (Succ W) Scope [Succ n;t]))
 (HU:derives G (fact R (Succ W) Scope [n;u]))
 (BN:derives G (Le n D)) (BT:derives G (Le t D)) (BU:derives G (Le u D)) :
 derives G (ArithmeticExistingRawSubstitution.result W R Zero u t).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;try rewrite ArithmeticSubstitutionModelRecovery.size_rename in PMR.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;try rewrite ArithmeticSubstitutionModelRecovery.size_rename in PHC.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;try rewrite ArithmeticSubstitutionModelRecovery.size_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;rewrite fact_rename in PHU;try rewrite ArithmeticSubstitutionModelRecovery.size_rename in PHU.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;try rewrite ArithmeticSubstitutionModelRecovery.size_rename in PBN.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;try rewrite ArithmeticSubstitutionModelRecovery.size_rename in PBT.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;try rewrite ArithmeticSubstitutionModelRecovery.size_rename in PBU.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (ArithmeticSubstitutionModelRecovery.syntax_limit D) (Succ (ArithmeticSubstitutionModelRecovery.syntax_limit D))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite !ArithmeticSubstitutionModelRecovery.syntax_limit_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite ArithmeticExistingRawSubstitution.result_rename.
 eapply with_small;[relax PMR|eapply and_right;apply here|relax PHC|relax PHS|relax PHU|relax PBN|relax PBT|relax PBU].
Defined.
Definition single G W R M T H D n I u t x
 (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticRawReplacementProgram.model M R (Succ W) T (Succ M)))
 (MH:derives G (ArithmeticHereditaryFacts.model M R (Succ W) H (Succ M)))
 (HI:derives G (ArithmeticHereditaryFacts.fact H (Succ M) ArithmeticHereditaryProgram.Identity [n;I]))
 (HC:derives G (Le (ArithmeticSubstitutionModelRecovery.size D) W))
 (HS:derives G (fact R (Succ W) Scope [Succ n;t]))
 (HU:derives G (fact R (Succ W) Scope [n;u]))
 (HR:derives G (ArithmeticRawReplacementProgram.fact T (Succ M) ArithmeticRawReplacementProgram.Replace [n;binary GExtend I u;t;x]))
 (BN:derives G (Le n D)) (BT:derives G (Le t D)) (BU:derives G (Le u D)) :
 derives G (fact R (Succ W) Substitute [Zero;u;t;x]).
Proof.
 pose proof (original_exists G W R D n u t MR HC HS HU BN BT BU) as EX.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;cbn [map rename_term] in PMR;try rewrite binary_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticRawReplacementProgram.model_rename in PMT;cbn [map rename_term] in PMT;try rewrite binary_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticHereditaryFacts.model_rename in PMH;cbn [map rename_term] in PMH;try rewrite binary_rename in PMH.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite ArithmeticHereditaryFacts.fact_rename in PHI;cbn [map rename_term] in PHI;try rewrite binary_rename in PHI.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS;try rewrite binary_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite ArithmeticRawReplacementProgram.fact_rename in PHR;cbn [map rename_term] in PHR;try rewrite binary_rename in PHR.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose (f:=fun i=>match i with 0=>shift_term W|1=>shift_term R|2=>shift_term M|3=>shift_term T|4=>shift_term H|5=>shift_term n|6=>shift_term I|7=>shift_term u|8=>shift_term t|9=>Var 0|_=>shift_term x end);
 assert (HP:derives C (ArithmeticRawSingleModelSyntax.inputs f)) by
 (apply and_intro;[relax PMR|apply and_intro;[relax PMT|apply and_intro;[relax PMH|apply and_intro;[relax PHI|apply and_intro;[relax PHS|apply and_intro;[eapply and_right;apply here|relax PHR]]]]]]);
 pose proof (ArithmeticRawSingleModels.construct C f HP) as EQ end.
 eapply transport;[|eapply and_right;apply here].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact EQ|exact tt]]]].
Defined.
End ArithmeticRawSingleSubstitution.
Print Assumptions ArithmeticRawSingleSubstitution.original_exists.
Print Assumptions ArithmeticRawSingleSubstitution.single.
