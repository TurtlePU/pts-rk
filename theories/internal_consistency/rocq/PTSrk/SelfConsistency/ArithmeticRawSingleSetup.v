(** Fixed actual models for agreement of raw replacement with ORIGINAL single substitution. No agreement or operation law is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticEnvironmentInsertionProgram ArithmeticInsertionShiftSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticElementaryIdentityExport ArithmeticVariableListBounds ArithmeticWitnessAssignments.
Module ArithmeticRawSingleSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticWitnessAssignments.ArithmeticWitnessAssignments.
Record parameters:=RawSingleParameters { input_bound:term; input_table:term; raw_bound:term; raw_table:term; source_env:term; syntax_bound:term; syntax_table:term; env_bound:term; env_table:term; lookup_bound:term; lookup_table:term; compare_bound:term; compare_table:term; insertion_bound:term; insertion_table:term; variable_bound:term; variable_table:term }.
Definition map_parameters (f:term->term) P:=RawSingleParameters (f (input_bound P)) (f (input_table P)) (f (raw_bound P)) (f (raw_table P)) (f (source_env P)) (f (syntax_bound P)) (f (syntax_table P)) (f (env_bound P)) (f (env_table P)) (f (lookup_bound P)) (f (lookup_table P)) (f (compare_bound P)) (f (compare_table P)) (f (insertion_bound P)) (f (insertion_table P)) (f (variable_bound P)) (f (variable_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [input_bound input_table raw_bound raw_table source_env syntax_bound syntax_table env_bound env_table lookup_bound lookup_table compare_bound compare_table insertion_bound insertion_table variable_bound variable_table];repeat rewrite H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun t=>t) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun t=>t) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply rename_shift. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply lift_shift. Qed.
Definition selected_limit P:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet
 [Add (input_bound P) (raw_bound P);Add (input_bound P) (raw_bound P);Add (input_bound P) (raw_bound P)].
Definition conditions P:=And (ArithmeticCheckerFacts.model (input_bound P) (input_table P) (Succ (input_bound P))) (And (ArithmeticRawReplacementProgram.model (raw_bound P) (input_table P) (Succ (input_bound P)) (raw_table P) (Succ (raw_bound P))) (And (ArithmeticHereditaryFacts.model (raw_bound P) (input_table P) (Succ (input_bound P)) (source_env P) (Succ (raw_bound P))) (And (ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))) (And (ArithmeticHereditaryFacts.model (env_bound P) (syntax_table P) (Succ (syntax_bound P)) (env_table P) (Succ (env_bound P))) (And (ArithmeticHereditaryFacts.model (lookup_bound P) (syntax_table P) (Succ (syntax_bound P)) (lookup_table P) (Succ (lookup_bound P))) (And (ArithmeticHereditaryFacts.model (compare_bound P) (syntax_table P) (Succ (syntax_bound P)) (compare_table P) (Succ (compare_bound P))) (And (ArithmeticEnvironmentInsertionProgram.model (insertion_bound P) (insertion_table P) (Succ (insertion_bound P))) (And (ArithmeticVariableEnvironmentProgram.model (variable_bound P) (syntax_table P) (Succ (syntax_bound P)) (variable_table P) (Succ (variable_bound P))) (And (Le (input_bound P) (syntax_bound P)) (And (Le (raw_bound P) (env_bound P)) (And (Le (input_bound P) (env_bound P)) (And (Le (env_bound P) (lookup_bound P)) (And (Le (lookup_bound P) (compare_bound P)) (And (Le (ArithmeticEnvironmentLookupShiftConstruction.limit (env_bound P)) (lookup_bound P)) (And (Le (ArithmeticEnvironmentLookupShiftConstruction.limit (lookup_bound P)) (compare_bound P)) (And (Le (ArithmeticVariableListBounds.limit (input_bound P)) (syntax_bound P)) (And (Le (ArithmeticVariableListBounds.limit (input_bound P)) (env_bound P)) (And (Le (selected_limit P) (env_bound P)) (And (Le (ArithmeticInsertionShiftSyntax.limit (env_bound P)) (insertion_bound P)) (And (ArithmeticVariableEnvironmentBounds.cover (syntax_bound P) (compare_bound P) (variable_bound P)) (And (Le (invoke Natural [Zero;Zero]) (syntax_bound P)) (Eq Zero Zero)))))))))))))))))))))).
Lemma conditions_rename P rho : rename_formula rho (conditions P)=conditions (rename_parameters rho P).
Proof. unfold conditions,selected_limit;cbn [rename_formula];rewrite !ArithmeticCheckerFacts.model_rename,ArithmeticRawReplacementProgram.model_rename,!ArithmeticHereditaryFacts.model_rename,ArithmeticEnvironmentInsertionProgram.model_rename,ArithmeticVariableEnvironmentProgram.model_rename,!ArithmeticEnvironmentLookupShiftConstruction.limit_rename,!ArithmeticVariableListBounds.limit_rename,ArithmeticInsertionShiftSyntax.limit_rename,ArithmeticVariableEnvironmentBounds.cover_rename;unfold ArithmeticHereditaryProgram.query;rewrite !invoke_rename;reflexivity. Qed.
Definition input_model G P (HM:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (input_bound P) (input_table P) (Succ (input_bound P))).
Proof. do 0 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition raw_model G P (HM:derives G (conditions P)) : derives G (ArithmeticRawReplacementProgram.model (raw_bound P) (input_table P) (Succ (input_bound P)) (raw_table P) (Succ (raw_bound P))).
Proof. do 1 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition source_model G P (HM:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (raw_bound P) (input_table P) (Succ (input_bound P)) (source_env P) (Succ (raw_bound P))).
Proof. do 2 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition syntax_model G P (HM:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))).
Proof. do 3 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition environment_model G P (HM:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (env_bound P) (syntax_table P) (Succ (syntax_bound P)) (env_table P) (Succ (env_bound P))).
Proof. do 4 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition lookup_model G P (HM:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (lookup_bound P) (syntax_table P) (Succ (syntax_bound P)) (lookup_table P) (Succ (lookup_bound P))).
Proof. do 5 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition comparison_model G P (HM:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (compare_bound P) (syntax_table P) (Succ (syntax_bound P)) (compare_table P) (Succ (compare_bound P))).
Proof. do 6 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition insertion_model G P (HM:derives G (conditions P)) : derives G (ArithmeticEnvironmentInsertionProgram.model (insertion_bound P) (insertion_table P) (Succ (insertion_bound P))).
Proof. do 7 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition variable_model G P (HM:derives G (conditions P)) : derives G (ArithmeticVariableEnvironmentProgram.model (variable_bound P) (syntax_table P) (Succ (syntax_bound P)) (variable_table P) (Succ (variable_bound P))).
Proof. do 8 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition syntax_inclusion G P (HM:derives G (conditions P)) : derives G (Le (input_bound P) (syntax_bound P)).
Proof. do 9 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition raw_inclusion G P (HM:derives G (conditions P)) : derives G (Le (raw_bound P) (env_bound P)).
Proof. do 10 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition input_inclusion G P (HM:derives G (conditions P)) : derives G (Le (input_bound P) (env_bound P)).
Proof. do 11 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition lookup_inclusion G P (HM:derives G (conditions P)) : derives G (Le (env_bound P) (lookup_bound P)).
Proof. do 12 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition comparison_inclusion G P (HM:derives G (conditions P)) : derives G (Le (lookup_bound P) (compare_bound P)).
Proof. do 13 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition lookup_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticEnvironmentLookupShiftConstruction.limit (env_bound P)) (lookup_bound P)).
Proof. do 14 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition comparison_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticEnvironmentLookupShiftConstruction.limit (lookup_bound P)) (compare_bound P)).
Proof. do 15 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition identity_syntax_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticVariableListBounds.limit (input_bound P)) (syntax_bound P)).
Proof. do 16 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition identity_environment_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticVariableListBounds.limit (input_bound P)) (env_bound P)).
Proof. do 17 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition selection_capacity G P (HM:derives G (conditions P)) : derives G (Le (selected_limit P) (env_bound P)).
Proof. do 18 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition insertion_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticInsertionShiftSyntax.limit (env_bound P)) (insertion_bound P)).
Proof. do 19 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition variable_capacity G P (HM:derives G (conditions P)) : derives G (ArithmeticVariableEnvironmentBounds.cover (syntax_bound P) (compare_bound P) (variable_bound P)).
Proof. do 20 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition zero_capacity G P (HM:derives G (conditions P)) : derives G (Le (invoke Natural [Zero;Zero]) (syntax_bound P)).
Proof. do 21 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
End ArithmeticRawSingleSetup.
