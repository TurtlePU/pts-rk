(** Fixed actual models for agreement of raw replacement with ORIGINAL single substitution. No agreement or operation law is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticEnvironmentInsertionProgram ArithmeticInsertionShiftSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticElementaryIdentityExport ArithmeticVariableListBounds ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSetup ArithmeticModelCarrier ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupTotalSyntax ArithmeticVariableLookup ArithmeticEnvironmentLookupFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleOperations.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleRoot ArithmeticOriginalModelExistence ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleModelSyntax.
Module ArithmeticRawSingleModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticWitnessAssignments.ArithmeticWitnessAssignments.
Import ArithmeticRawSingleSetup.ArithmeticRawSingleSetup.
Import ArithmeticRawSingleOperations.ArithmeticRawSingleOperations.
Import ArithmeticRawSingleModelSyntax.ArithmeticRawSingleModelSyntax.
Definition ready G f S A U V J Q (HI:derives G (inputs f))
 (MS:derives G (model (syntax_size (f 0)) S (Succ (syntax_size (f 0)))))
 (MA:derives G (ArithmeticHereditaryFacts.model (env_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) A (Succ (env_size (f 0) (f 2)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lookup_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) U (Succ (lookup_size (f 0) (f 2)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (compare_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) V (Succ (compare_size (f 0) (f 2)))))
 (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model (insert_size (f 0) (f 2)) J (Succ (insert_size (f 0) (f 2)))))
 (MQ:derives G (ArithmeticVariableEnvironmentProgram.model (variable_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) Q (Succ (variable_size (f 0) (f 2))))) : derives G (conditions (instance f S A U V J Q)).
Proof.
 unfold conditions;apply and_intro;[exact (base_model G f HI)|].
 apply and_intro;[exact (base_raw G f HI)|].
 apply and_intro;[exact (base_env G f HI)|].
 apply and_intro;[exact MS|].
 apply and_intro;[exact MA|].
 apply and_intro;[exact MU|].
 apply and_intro;[exact MV|].
 apply and_intro;[exact MJ|].
 apply and_intro;[exact MQ|].
 apply and_intro;[ apply ArithmeticAdditionCancellation.extend_right |].
 apply and_intro;[ apply ArithmeticAdditionCancellation.extend_right |].
 apply and_intro;[ eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left] |].
 apply and_intro;[ apply ArithmeticAdditionCancellation.extend_right |].
 apply and_intro;[ apply ArithmeticAdditionCancellation.extend_right |].
 apply and_intro;[ apply ArithmeticDigitBounds.extend_left |].
 apply and_intro;[ apply ArithmeticDigitBounds.extend_left |].
 apply and_intro;[ eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left] |].
 apply and_intro;[ eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;apply ArithmeticDigitBounds.extend_left] |].
 apply and_intro;[ eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;apply ArithmeticDigitBounds.extend_left] |].
 apply and_intro;[ apply reflexive |].
 apply and_intro;[ apply reflexive |].
 apply and_intro;[ eapply transitive;apply ArithmeticDigitBounds.extend_left |].
 apply eq_reflexivity.
Defined.
Definition from_tables G f S A U V J Q (HI:derives G (inputs f))
 (MS:derives G (model (syntax_size (f 0)) S (Succ (syntax_size (f 0)))))
 (MA:derives G (ArithmeticHereditaryFacts.model (env_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) A (Succ (env_size (f 0) (f 2)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lookup_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) U (Succ (lookup_size (f 0) (f 2)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (compare_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) V (Succ (compare_size (f 0) (f 2)))))
 (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model (insert_size (f 0) (f 2)) J (Succ (insert_size (f 0) (f 2)))))
 (MQ:derives G (ArithmeticVariableEnvironmentProgram.model (variable_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) Q (Succ (variable_size (f 0) (f 2))))) : derives G (output f).
Proof.
 eapply (ArithmeticRawSingleRoot.zero_agreement G (instance f S A U V J Q));[exact (ready G f S A U V J Q HI MS MA MU MV MJ MQ)| | | |].
 - eapply and_left;do 3 eapply and_right;exact HI.
 - eapply and_left;do 4 eapply and_right;exact HI.
 - eapply and_left;do 5 eapply and_right;exact HI.
 - do 6 eapply and_right;exact HI.
Defined.
Definition after_insertion G f S A U V J (HI:derives G (inputs f))
 (MS:derives G (model (syntax_size (f 0)) S (Succ (syntax_size (f 0)))))
 (MA:derives G (ArithmeticHereditaryFacts.model (env_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) A (Succ (env_size (f 0) (f 2)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lookup_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) U (Succ (lookup_size (f 0) (f 2)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (compare_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) V (Succ (compare_size (f 0) (f 2)))))
 (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model (insert_size (f 0) (f 2)) J (Succ (insert_size (f 0) (f 2))))) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PS.
 pose proof (renaming _ _ Datatypes.S MA) as PA;rewrite ArithmeticHereditaryFacts.model_rename in PA;cbn [rename_term] in PA;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PA.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite ArithmeticHereditaryFacts.model_rename in PU;cbn [rename_term] in PU;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PU.
 pose proof (renaming _ _ Datatypes.S MV) as PV;rewrite ArithmeticHereditaryFacts.model_rename in PV;cbn [rename_term] in PV;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PV.
 pose proof (renaming _ _ Datatypes.S MJ) as PJ;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PJ;cbn [rename_term] in PJ;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PJ.
 pose proof (ArithmeticVariableEnvironmentProgram.exists_model G (variable_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) (Succ (variable_size (f 0) (f 2)))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply from_tables;[relax PI|relax PS|relax PA|relax PU|relax PV|relax PJ|eapply and_right;apply here].
Defined.
Definition after_comparison G f S A U V (HI:derives G (inputs f))
 (MS:derives G (model (syntax_size (f 0)) S (Succ (syntax_size (f 0)))))
 (MA:derives G (ArithmeticHereditaryFacts.model (env_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) A (Succ (env_size (f 0) (f 2)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lookup_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) U (Succ (lookup_size (f 0) (f 2)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (compare_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) V (Succ (compare_size (f 0) (f 2))))) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PS.
 pose proof (renaming _ _ Datatypes.S MA) as PA;rewrite ArithmeticHereditaryFacts.model_rename in PA;cbn [rename_term] in PA;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PA.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite ArithmeticHereditaryFacts.model_rename in PU;cbn [rename_term] in PU;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PU.
 pose proof (renaming _ _ Datatypes.S MV) as PV;rewrite ArithmeticHereditaryFacts.model_rename in PV;cbn [rename_term] in PV;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PV.
 pose proof (ArithmeticEnvironmentInsertionProgram.exists_model G (insert_size (f 0) (f 2)) (Succ (insert_size (f 0) (f 2)))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply after_insertion;[relax PI|relax PS|relax PA|relax PU|relax PV|eapply and_right;apply here].
Defined.
Definition after_lookup G f S A U (HI:derives G (inputs f))
 (MS:derives G (model (syntax_size (f 0)) S (Succ (syntax_size (f 0)))))
 (MA:derives G (ArithmeticHereditaryFacts.model (env_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) A (Succ (env_size (f 0) (f 2)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lookup_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) U (Succ (lookup_size (f 0) (f 2))))) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PS.
 pose proof (renaming _ _ Datatypes.S MA) as PA;rewrite ArithmeticHereditaryFacts.model_rename in PA;cbn [rename_term] in PA;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PA.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite ArithmeticHereditaryFacts.model_rename in PU;cbn [rename_term] in PU;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PU.
 pose proof (ArithmeticHereditaryFacts.exists_model G (compare_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) (Succ (compare_size (f 0) (f 2)))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply after_comparison;[relax PI|relax PS|relax PA|relax PU|eapply and_right;apply here].
Defined.
Definition after_environment G f S A (HI:derives G (inputs f))
 (MS:derives G (model (syntax_size (f 0)) S (Succ (syntax_size (f 0)))))
 (MA:derives G (ArithmeticHereditaryFacts.model (env_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) A (Succ (env_size (f 0) (f 2))))) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PS.
 pose proof (renaming _ _ Datatypes.S MA) as PA;rewrite ArithmeticHereditaryFacts.model_rename in PA;cbn [rename_term] in PA;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PA.
 pose proof (ArithmeticHereditaryFacts.exists_model G (lookup_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) (Succ (lookup_size (f 0) (f 2)))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply after_lookup;[relax PI|relax PS|relax PA|eapply and_right;apply here].
Defined.
Definition after_syntax G f S (HI:derives G (inputs f))
 (MS:derives G (model (syntax_size (f 0)) S (Succ (syntax_size (f 0))))) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in PS.
 pose proof (ArithmeticHereditaryFacts.exists_model G (env_size (f 0) (f 2)) S (Succ (syntax_size (f 0))) (Succ (env_size (f 0) (f 2)))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply after_environment;[relax PI|relax PS|eapply and_right;apply here].
Defined.
Definition construct G f  (HI:derives G (inputs f))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (syntax_size (f 0)) (Succ (syntax_size (f 0)))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?syntax_size_rename,?env_size_rename,?lookup_size_rename,?compare_size_rename,?insert_size_rename,?variable_size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply after_syntax;[relax PI|eapply and_right;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 11
 (let f:=fun i=>Var (10-i) in Imp (inputs f) (output f)).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 11 apply all_intro;apply imp_intro;apply construct;apply here. Defined.
End ArithmeticRawSingleModels.
Print Assumptions ArithmeticRawSingleModels.construct.
Print Assumptions ArithmeticRawSingleModels.universal.
