(** Construct both target counted models and actual endpoint offsets, returning exact-count Standard transport from the original target scope and source certificate. Supporting head-offset setup remains explicit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetModelSyntax ArithmeticStandardOffsetWitnesses ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticFiniteSetActions.
Module ArithmeticStandardOffsetModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetModelSyntax.ArithmeticStandardOffsetModelSyntax.
Definition preconditions P:=And (insertion_conditions_f P) (And (source_path_f P) (And (source_standard_f P) (And (scope_capacity_f P) (weak_scope_capacity_f P)))).
Lemma preconditions_rename P f : rename_formula f (preconditions P)=preconditions (rename_parameters f P).
Proof. unfold preconditions;cbn [rename_formula];rewrite insertion_conditions_rename,source_path_rename,source_standard_rename,scope_capacity_rename,weak_scope_capacity_rename;reflexivity. Qed.
Definition ready G P H D (HM:derives G (preconditions P))
 (MH:derives G (ArithmeticHeadPathProgram.model (path_limit P) (out_aux P) (Succ (out_aux_bound P)) H))
 (MD:derives G (ArithmeticStandardProgram.model (standard_limit P) H (Succ (path_limit P)) D)) : derives G (conditions (instance P H D)).
Proof.
 unfold conditions;apply and_intro;[eapply and_left;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[exact MH|apply and_intro;[exact MD|]].
 apply and_intro;[apply ArithmeticOrderDeductions.reflexive|apply and_intro;[apply ArithmeticOrderDeductions.reflexive|]].
 apply and_intro;[eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM|apply eq_reflexivity].
Defined.
Definition after_path G P n k e t j u H
 (HM:derives G (preconditions P))
 (HK:derives G (Le k n))
 (HE:derives G (Le e (src_bound P)))
 (HS:derives G (scope P n u))
 (HF:derives G (source P n t j u))
 (MH:derives G (ArithmeticHeadPathProgram.model (path_limit P) (out_aux P) (Succ (out_aux_bound P)) H))
 (BH:derives G (Le H (storage P))) : derives G (package P n k e t j u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;cbn [rename_formula] in PHM;rewrite preconditions_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;cbn [rename_formula] in PHE;cbn [rename_term] in PHE.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;cbn [rename_formula] in PHS;rewrite scope_rename in PHS;cbn [rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;cbn [rename_formula] in PHF;rewrite source_rename in PHF;cbn [rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;cbn [rename_formula] in PMH;rewrite ArithmeticHeadPathProgram.model_rename,path_limit_rename in PMH;cbn [rename_term] in PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite storage_rename in PBH;cbn [rename_term] in PBH.
 pose proof (ArithmeticStandardProgram.exists_model G (standard_limit P) H (Succ (path_limit P))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite !path_limit_rename,!standard_limit_rename in V.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply (ArithmeticStandardOffsetWitnesses.construct _ (rename_parameters Datatypes.S P));[|apply under;exact PBH| |apply under;exact PHK|apply under;exact PHE|apply under;exact PHS|apply under;exact PHF].
 - eapply ready;[apply under;exact PHM|apply under;exact PMH|eapply and_right;apply here].
 - eapply ArithmeticStandardOffsetWitnesses.standard_storage;eapply and_left;apply here.
Defined.
Definition construct G P n k e t j u
 (HM:derives G (preconditions P))
 (HK:derives G (Le k n))
 (HE:derives G (Le e (src_bound P)))
 (HS:derives G (scope P n u))
 (HF:derives G (source P n t j u)) : derives G (package P n k e t j u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;cbn [rename_formula] in PHM;rewrite preconditions_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;cbn [rename_formula] in PHE;cbn [rename_term] in PHE.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;cbn [rename_formula] in PHS;rewrite scope_rename in PHS;cbn [rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;cbn [rename_formula] in PHF;rewrite source_rename in PHF;cbn [rename_term] in PHF.
 pose proof (ArithmeticHeadPathProgram.exists_model G (path_limit P) (out_aux P) (Succ (out_aux_bound P))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite !path_limit_rename in V.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_path _ (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHE|apply under;exact PHS|apply under;exact PHF|eapply and_right;apply here|].
 eapply ArithmeticStandardOffsetWitnesses.path_storage;eapply and_left;apply here.
Defined.

End ArithmeticStandardOffsetModels.
