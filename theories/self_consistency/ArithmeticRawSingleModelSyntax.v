(** Fixed actual models for agreement of raw replacement with ORIGINAL single substitution. No agreement or operation law is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticEnvironmentInsertionProgram ArithmeticInsertionShiftSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticElementaryIdentityExport ArithmeticVariableListBounds ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSetup ArithmeticModelCarrier ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupTotalSyntax ArithmeticVariableLookup ArithmeticEnvironmentLookupFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleOperations.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleRoot ArithmeticOriginalModelExistence ArithmeticFiniteSetActions.
Module ArithmeticRawSingleModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticWitnessAssignments.ArithmeticWitnessAssignments.
Import ArithmeticRawSingleSetup.ArithmeticRawSingleSetup.
Import ArithmeticRawSingleOperations.ArithmeticRawSingleOperations.
Definition syntax_size B:=Add B (Add (ArithmeticVariableListBounds.limit B) (invoke Natural [Zero;Zero])).
Definition selection_size B M:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [Add B M;Add B M;Add B M].
Definition env_size B M:=Add M (Add B (Add (ArithmeticVariableListBounds.limit B) (selection_size B M))).
Definition lookup_size B M:=Add (env_size B M) (ArithmeticEnvironmentLookupShiftConstruction.limit (env_size B M)).
Definition compare_size B M:=Add (lookup_size B M) (ArithmeticEnvironmentLookupShiftConstruction.limit (lookup_size B M)).
Definition insert_size B M:=ArithmeticInsertionShiftSyntax.limit (env_size B M).
Definition variable_size B M:=ArithmeticVariableEnvironmentProgram.query (Succ (Succ (syntax_size B))) (compare_size B M).
Lemma syntax_size_rename B rho : rename_term rho (syntax_size B)=syntax_size (rename_term rho B).
Proof. unfold syntax_size;cbn [rename_term];rewrite ArithmeticVariableListBounds.limit_rename,!invoke_rename;reflexivity. Qed.
Lemma selection_size_rename B M rho : rename_term rho (selection_size B M)=selection_size (rename_term rho B) (rename_term rho M).
Proof. unfold selection_size,ArithmeticHereditaryProgram.query;cbn [rename_term];rewrite invoke_rename;reflexivity. Qed.
Lemma env_size_rename B M rho : rename_term rho (env_size B M)=env_size (rename_term rho B) (rename_term rho M).
Proof. unfold env_size;cbn [rename_term];rewrite ArithmeticVariableListBounds.limit_rename,selection_size_rename;reflexivity. Qed.
Lemma lookup_size_rename B M rho : rename_term rho (lookup_size B M)=lookup_size (rename_term rho B) (rename_term rho M).
Proof. unfold lookup_size;cbn [rename_term];rewrite env_size_rename,ArithmeticEnvironmentLookupShiftConstruction.limit_rename,env_size_rename;reflexivity. Qed.
Lemma compare_size_rename B M rho : rename_term rho (compare_size B M)=compare_size (rename_term rho B) (rename_term rho M).
Proof. unfold compare_size;cbn [rename_term];rewrite lookup_size_rename,ArithmeticEnvironmentLookupShiftConstruction.limit_rename,lookup_size_rename;reflexivity. Qed.
Lemma insert_size_rename B M rho : rename_term rho (insert_size B M)=insert_size (rename_term rho B) (rename_term rho M).
Proof. unfold insert_size;cbn [rename_term];rewrite ArithmeticInsertionShiftSyntax.limit_rename,env_size_rename;reflexivity. Qed.
Lemma variable_size_rename B M rho : rename_term rho (variable_size B M)=variable_size (rename_term rho B) (rename_term rho M).
Proof. unfold variable_size;cbn [rename_term];rewrite ArithmeticVariableEnvironmentProgram.query_rename;cbn [rename_term];rewrite syntax_size_rename,compare_size_rename;reflexivity. Qed.
Definition instance (f:nat->term) S A U V J Q:=RawSingleParameters (f 0) (f 1) (f 2) (f 3) (f 4)
 (syntax_size (f 0)) S (env_size (f 0) (f 2)) A (lookup_size (f 0) (f 2)) U
 (compare_size (f 0) (f 2)) V (insert_size (f 0) (f 2)) J (variable_size (f 0) (f 2)) Q.
Lemma instance_rename f S A U V J Q rho : rename_parameters rho (instance f S A U V J Q)=
 instance (fun i=>rename_term rho (f i)) (rename_term rho S) (rename_term rho A) (rename_term rho U) (rename_term rho V) (rename_term rho J) (rename_term rho Q).
Proof. unfold instance,rename_parameters,map_parameters;cbn [input_bound input_table raw_bound raw_table source_env syntax_bound syntax_table env_bound env_table lookup_bound lookup_table compare_bound compare_table insertion_bound insertion_table variable_bound variable_table];rewrite syntax_size_rename,env_size_rename,lookup_size_rename,compare_size_rename,insert_size_rename,variable_size_rename;reflexivity. Qed.
Definition inputs (f:nat->term):=And (model (f 0) (f 1) (Succ (f 0)))
 (And (ArithmeticRawReplacementProgram.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2)))
 (And (ArithmeticHereditaryFacts.model (f 2) (f 1) (Succ (f 0)) (f 4) (Succ (f 2)))
 (And (ArithmeticHereditaryFacts.fact (f 4) (Succ (f 2)) ArithmeticHereditaryProgram.Identity [f 5;f 6])
 (And (fact (f 1) (Succ (f 0)) Scope [Succ (f 5);f 8])
 (And (fact (f 1) (Succ (f 0)) Substitute [Zero;f 7;f 8;f 9])
 (ArithmeticRawReplacementProgram.fact (f 3) (Succ (f 2)) ArithmeticRawReplacementProgram.Replace [f 5;binary GExtend (f 6) (f 7);f 8;f 10])))))).
Definition output (f:nat->term):=Eq (f 10) (f 9).
Lemma inputs_rename f rho : rename_formula rho (inputs f)=inputs (fun i=>rename_term rho (f i)).
Proof. unfold inputs;cbn [rename_formula];rewrite model_rename,ArithmeticRawReplacementProgram.model_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticHereditaryFacts.fact_rename,!fact_rename,ArithmeticRawReplacementProgram.fact_rename;cbn [map];rewrite binary_rename;reflexivity. Qed.
Lemma output_rename f rho : rename_formula rho (output f)=output (fun i=>rename_term rho (f i)).
Proof. reflexivity. Qed.
Definition base_model G f (H:derives G (inputs f)) : derives G (model (f 0) (f 1) (Succ (f 0))).
Proof. exact (and_left _ _ _ H). Defined.
Definition base_raw G f (H:derives G (inputs f)) : derives G (ArithmeticRawReplacementProgram.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2))).
Proof. exact (and_left _ _ _ (and_right _ _ _ H)). Defined.
Definition base_env G f (H:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.model (f 2) (f 1) (Succ (f 0)) (f 4) (Succ (f 2))).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))). Defined.
End ArithmeticRawSingleModelSyntax.
