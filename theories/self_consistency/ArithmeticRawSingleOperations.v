(** Fixed actual models for agreement of raw replacement with ORIGINAL single substitution. No agreement or operation law is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticEnvironmentInsertionProgram ArithmeticInsertionShiftSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticElementaryIdentityExport ArithmeticVariableListBounds ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSetup ArithmeticModelCarrier ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupTotalSyntax ArithmeticVariableLookup ArithmeticEnvironmentLookupFunctionality.
Module ArithmeticRawSingleOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticWitnessAssignments.ArithmeticWitnessAssignments.
Import ArithmeticRawSingleSetup.ArithmeticRawSingleSetup.
Definition input P op xs:=ArithmeticCheckerFacts.fact (input_table P) (Succ (input_bound P)) op xs.
Lemma input_rename P op xs rho : rename_formula rho (input P op xs)=input (rename_parameters rho P) op (map (rename_term rho) xs).
Proof. unfold input;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma input_subst P op xs rho : subst_formula rho (input P op xs)=input (subst_parameters rho P) op (map (subst_term rho) xs).
Proof. unfold input;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition raw P op xs:=ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (raw_bound P)) op xs.
Lemma raw_rename P op xs rho : rename_formula rho (raw P op xs)=raw (rename_parameters rho P) op (map (rename_term rho) xs).
Proof. unfold raw;rewrite ArithmeticRawReplacementProgram.fact_rename;reflexivity. Qed.
Lemma raw_subst P op xs rho : subst_formula rho (raw P op xs)=raw (subst_parameters rho P) op (map (subst_term rho) xs).
Proof. unfold raw;rewrite ArithmeticRawReplacementProgram.fact_subst;reflexivity. Qed.
Definition original P op xs:=ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) op xs.
Lemma original_rename P op xs rho : rename_formula rho (original P op xs)=original (rename_parameters rho P) op (map (rename_term rho) xs).
Proof. unfold original;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma original_subst P op xs rho : subst_formula rho (original P op xs)=original (subst_parameters rho P) op (map (subst_term rho) xs).
Proof. unfold original;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition environment P op xs:=ArithmeticHereditaryFacts.fact (env_table P) (Succ (env_bound P)) op xs.
Lemma environment_rename P op xs rho : rename_formula rho (environment P op xs)=environment (rename_parameters rho P) op (map (rename_term rho) xs).
Proof. unfold environment;rewrite ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma environment_subst P op xs rho : subst_formula rho (environment P op xs)=environment (subst_parameters rho P) op (map (subst_term rho) xs).
Proof. unfold environment,ArithmeticHereditaryFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition lookup P E i u:=ArithmeticHereditaryFacts.fact (lookup_table P) (Succ (lookup_bound P)) ArithmeticHereditaryProgram.EnvGet [E;i;u].
Lemma lookup_rename P E i u rho : rename_formula rho (lookup P E i u)=lookup (rename_parameters rho P) (rename_term rho E) (rename_term rho i) (rename_term rho u).
Proof. unfold lookup;rewrite ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma lookup_subst P E i u rho : subst_formula rho (lookup P E i u)=lookup (subst_parameters rho P) (subst_term rho E) (subst_term rho i) (subst_term rho u).
Proof. unfold lookup,ArithmeticHereditaryFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition comparison P op xs:=ArithmeticHereditaryFacts.fact (compare_table P) (Succ (compare_bound P)) op xs.
Lemma comparison_rename P op xs rho : rename_formula rho (comparison P op xs)=comparison (rename_parameters rho P) op (map (rename_term rho) xs).
Proof. unfold comparison;rewrite ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma comparison_subst P op xs rho : subst_formula rho (comparison P op xs)=comparison (subst_parameters rho P) op (map (subst_term rho) xs).
Proof. unfold comparison,ArithmeticHereditaryFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition identity P n I:=environment P ArithmeticHereditaryProgram.Identity [n;I].
Lemma identity_rename P n I rho : rename_formula rho (identity P n I)=identity (rename_parameters rho P) (rename_term rho n) (rename_term rho I).
Proof. unfold identity;rewrite environment_rename;reflexivity. Qed.
Lemma identity_subst P n I rho : subst_formula rho (identity P n I)=identity (subst_parameters rho P) (subst_term rho n) (subst_term rho I).
Proof. unfold identity;rewrite environment_subst;reflexivity. Qed.
Definition scoped P n I:=environment P ArithmeticHereditaryProgram.EnvScope [n;n;I].
Lemma scoped_rename P n I rho : rename_formula rho (scoped P n I)=scoped (rename_parameters rho P) (rename_term rho n) (rename_term rho I).
Proof. unfold scoped;rewrite environment_rename;reflexivity. Qed.
Lemma scoped_subst P n I rho : subst_formula rho (scoped P n I)=scoped (subst_parameters rho P) (subst_term rho n) (subst_term rho I).
Proof. unfold scoped;rewrite environment_subst;reflexivity. Qed.
Definition inserted P k I E:=ArithmeticEnvironmentInsertionProgram.fact (insertion_table P) (Succ (insertion_bound P)) k I E.
Lemma inserted_rename P k I E rho : rename_formula rho (inserted P k I E)=inserted (rename_parameters rho P) (rename_term rho k) (rename_term rho I) (rename_term rho E).
Proof. unfold inserted;rewrite ArithmeticEnvironmentInsertionProgram.fact_rename;reflexivity. Qed.
Lemma inserted_subst P k I E rho : subst_formula rho (inserted P k I E)=inserted (subst_parameters rho P) (subst_term rho k) (subst_term rho I) (subst_term rho E).
Proof. unfold inserted;rewrite ArithmeticEnvironmentInsertionProgram.fact_subst;reflexivity. Qed.
Definition input_field G P op xs j (HF:derives G (input P op xs)) : derives G (Le (nth j xs Zero) (input_bound P)).
Proof. apply reflects;exact (field_bound G (input_table P) (Succ (input_bound P)) op xs j HF). Defined.
Definition raw_field G P op xs j (HF:derives G (raw P op xs)) : derives G (Le (nth j xs Zero) (raw_bound P)).
Proof. apply reflects;exact (field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot op) xs j HF). Defined.
Definition environment_field G P op xs j (HF:derives G (environment P op xs)) : derives G (Le (nth j xs Zero) (env_bound P)).
Proof. apply reflects;exact (field_bound G (env_table P) (Succ (env_bound P)) (ArithmeticHereditaryProgram.slot op) xs j HF). Defined.
Definition input_lift G P op xs (HM:derives G (conditions P)) (HF:derives G (input P op xs)) : derives G (original P op xs).
Proof. eapply ArithmeticModelCarrier.original_fact;[exact (syntax_inclusion G P HM)|exact (input_model G P HM)|exact (syntax_model G P HM)|exact HF]. Defined.
Definition source_lift G P op xs (HM:derives G (conditions P))
 (HF:derives G (ArithmeticHereditaryFacts.fact (source_env P) (Succ (raw_bound P)) op xs)) : derives G (environment P op xs).
Proof. eapply ArithmeticHereditaryCarrier.two_model_fact;
 [exact (raw_inclusion G P HM)|exact (syntax_inclusion G P HM)|exact (input_model G P HM)|exact (syntax_model G P HM)|exact (source_model G P HM)|exact (environment_model G P HM)|exact HF]. Defined.
Definition raw_get G P E i u (HM:derives G (conditions P))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Get [E;i;u])) : derives G
 (environment P ArithmeticHereditaryProgram.EnvGet [E;i;u]).
Proof. apply source_lift;[exact HM|].
 exact (ArithmeticSharedEnvironmentAgreement.get_preserved G false true (raw_bound P) (input_table P) (Succ (input_bound P)) (raw_table P) (source_env P) E i u (raw_model G P HM) (source_model G P HM) HF). Defined.
Definition raw_map G P E F (HM:derives G (conditions P))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;F])) : derives G
 (environment P ArithmeticHereditaryProgram.EnvShift [E;F]).
Proof. apply source_lift;[exact HM|].
 exact (ArithmeticSharedEnvironmentAgreement.map_preserved G false true (raw_bound P) (input_table P) (Succ (input_bound P)) (raw_table P) (source_env P) E F (raw_model G P HM) (source_model G P HM) HF). Defined.
Definition environment_lookup G P E i u (HM:derives G (conditions P))
 (HF:derives G (environment P ArithmeticHereditaryProgram.EnvGet [E;i;u])) : derives G (lookup P E i u).
Proof. eapply ArithmeticHereditaryCarrier.two_model_fact;
 [exact (lookup_inclusion G P HM)|apply reflexive|exact (syntax_model G P HM)|exact (syntax_model G P HM)|exact (environment_model G P HM)|exact (lookup_model G P HM)|exact HF]. Defined.
Definition lookup_comparison G P E i u (HM:derives G (conditions P)) (HF:derives G (lookup P E i u)) :
 derives G (comparison P ArithmeticHereditaryProgram.EnvGet [E;i;u]).
Proof. eapply ArithmeticHereditaryCarrier.two_model_fact;
 [exact (comparison_inclusion G P HM)|apply reflexive|exact (syntax_model G P HM)|exact (syntax_model G P HM)|exact (lookup_model G P HM)|exact (comparison_model G P HM)|exact HF]. Defined.
Definition environment_comparison G P op xs (HM:derives G (conditions P)) (HF:derives G (environment P op xs)) :
 derives G (comparison P op xs).
Proof. eapply ArithmeticHereditaryCarrier.two_model_fact;
 [eapply transitive;[exact (lookup_inclusion G P HM)|exact (comparison_inclusion G P HM)]|apply reflexive|exact (syntax_model G P HM)|exact (syntax_model G P HM)|exact (environment_model G P HM)|exact (comparison_model G P HM)|exact HF]. Defined.
Definition identity_get G P n I i a (HM:derives G (conditions P)) (HI:derives G (identity P n I))
 (HS:derives G (scoped P n I)) (HN:derives G (input P Natural [a;i]))
 (HK:derives G (Le (Succ i) n)) : derives G (lookup P I i (unary TVar a)).
Proof.
 pose proof (ArithmeticEnvironmentLookupTotality.lookup_total G (env_bound P) (syntax_table P) (Succ (syntax_bound P)) (env_table P) (lookup_bound P) (lookup_table P) I n n i
 (environment_model G P HM) (lookup_model G P HM) (lookup_capacity G P HM) HS HK) as EX.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite identity_rename in PI.
 pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite input_rename in PN.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite lookup_rename,unary_rename.
 eapply ArithmeticFactTransport.transport;[|eapply and_right;apply here].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]].
 eapply ArithmeticVariableLookup.identity_lookup;
 [apply syntax_model;relax PM|apply comparison_model;relax PM|apply variable_model;relax PM|
  apply variable_capacity;relax PM|apply zero_capacity;relax PM| | |].
 - eapply environment_comparison;[relax PM|relax PI].
 - eapply lookup_comparison;[relax PM|eapply and_right;apply here].
 - eapply input_lift;[relax PM|relax PN].
Defined.
Definition selected_head G P E k u (HM:derives G (conditions P))
 (BE:derives G (Le E (raw_bound P))) (BK:derives G (Le k (input_bound P))) (BU:derives G (Le u (input_bound P))) :
 derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [E;k;u]) (env_bound P)).
Proof.
 eapply transitive;[|exact (selection_capacity G P HM)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[eapply transitive;[exact BE|apply ArithmeticDigitBounds.extend_left]|]].
 apply pair_monotone;[eapply transitive;[exact BK|apply ArithmeticAdditionCancellation.extend_right]|].
 apply pair_monotone;[eapply transitive;[exact BU|apply ArithmeticAdditionCancellation.extend_right]|apply reflexive].
Defined.
Definition selected_recover G P E k u (HM:derives G (conditions P))
 (BE:derives G (Le E (raw_bound P))) (BK:derives G (Le k (input_bound P))) (BU:derives G (Le u (input_bound P)))
 (HF:derives G (lookup P E k u)) : derives G (environment P ArithmeticHereditaryProgram.EnvGet [E;k;u]).
Proof. eapply ArithmeticEnvironmentLookupReconstruction.reconstruct;
 [exact (lookup_model G P HM)|exact (environment_model G P HM)|exact HF|exact (selected_head G P E k u HM BE BK BU)]. Defined.
End ArithmeticRawSingleOperations.
Print Assumptions ArithmeticRawSingleOperations.identity_get.
Print Assumptions ArithmeticRawSingleOperations.selected_recover.
