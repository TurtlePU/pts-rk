(** Reuse the actual iterated-environment parameters and three new finite tables. All carriers are explicit elementary expressions; the conditions contain only literal model certificates. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHornModelSubstitution ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentModelActions ArithmeticIteratedEnvironmentSyntax ArithmeticOffsetEnvironmentSetup ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticRawReplacementTotalBounds ArithmeticRawSubstitutionBounds ArithmeticEnvironmentLookupShiftConstruction.
Module ArithmeticRawReplacementTotalSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Record parameters:=RawReplacementTotalParameters {
 environments:ArithmeticIteratedEnvironmentSetup.parameters;
 lookup_table:term;
 syntax_table:term;
 raw_table:term
}.
Definition map_parameters (f:term->term) P:=RawReplacementTotalParameters
 (ArithmeticIteratedEnvironmentSetup.map_parameters f (environments P)) (f (lookup_table P)) (f (syntax_table P)) (f (raw_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [environments lookup_table syntax_table raw_table];rewrite !H;f_equal;apply ArithmeticIteratedEnvironmentSetup.map_parameters_ext;exact H. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [environments lookup_table syntax_table raw_table];rewrite ArithmeticIteratedEnvironmentSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [environments lookup_table syntax_table raw_table];rewrite ArithmeticIteratedEnvironmentSetup.map_parameters_identity;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lift_shift. Qed.
Definition source_bound P:=ArithmeticIteratedEnvironmentSetup.base_bound (environments P).
Definition source_table P:=ArithmeticIteratedEnvironmentSetup.base_table (environments P).
Definition environment_bound P:=ArithmeticIteratedEnvironmentSetup.target_bound (environments P).
Definition completion_bound P:=ArithmeticIteratedEnvironmentSetup.completion_bound (environments P).
Definition completion_table P:=ArithmeticIteratedEnvironmentSetup.completion_table (environments P).
Definition lookup_bound P:=ArithmeticEnvironmentLookupShiftConstruction.limit (environment_bound P).
Definition replacement_limit P:=ArithmeticRawReplacementTotalBounds.limit (source_bound P) (environment_bound P).
Definition bound P:=Add (lookup_bound P) (Add (source_bound P) (Add (environment_bound P) (replacement_limit P))).
Definition quantifier_bound P:=Add (ArithmeticIteratedEnvironmentSetup.source_bound (environments P)) (Add (source_bound P) (environment_bound P)).
Lemma lookup_bound_rename P f : rename_term f (lookup_bound P)=lookup_bound (rename_parameters f P).
Proof. unfold lookup_bound;cbn [rename_term];rewrite ArithmeticEnvironmentLookupShiftConstruction.limit_rename;reflexivity. Qed.
Lemma lookup_bound_subst P f : subst_term f (lookup_bound P)=lookup_bound (subst_parameters f P).
Proof. unfold lookup_bound;cbn [subst_term];rewrite ArithmeticEnvironmentLookupShiftConstruction.limit_subst;reflexivity. Qed.
Lemma replacement_limit_rename P f : rename_term f (replacement_limit P)=replacement_limit (rename_parameters f P).
Proof. unfold replacement_limit;cbn [rename_term];rewrite ArithmeticRawSubstitutionBounds.limit_rename;reflexivity. Qed.
Lemma replacement_limit_subst P f : subst_term f (replacement_limit P)=replacement_limit (subst_parameters f P).
Proof. unfold replacement_limit;cbn [subst_term];rewrite ArithmeticRawSubstitutionBounds.limit_subst;reflexivity. Qed.
Lemma bound_rename P f : rename_term f (bound P)=bound (rename_parameters f P).
Proof. unfold bound,lookup_bound,replacement_limit;cbn [rename_term];rewrite ArithmeticEnvironmentLookupShiftConstruction.limit_rename,ArithmeticRawSubstitutionBounds.limit_rename;reflexivity. Qed.
Lemma bound_subst P f : subst_term f (bound P)=bound (subst_parameters f P).
Proof. unfold bound,lookup_bound,replacement_limit;cbn [subst_term];rewrite ArithmeticEnvironmentLookupShiftConstruction.limit_subst,ArithmeticRawSubstitutionBounds.limit_subst;reflexivity. Qed.
Lemma quantifier_bound_rename P f : rename_term f (quantifier_bound P)=quantifier_bound (rename_parameters f P).
Proof. unfold quantifier_bound;cbn [rename_term];reflexivity. Qed.
Lemma quantifier_bound_subst P f : subst_term f (quantifier_bound P)=quantifier_bound (subst_parameters f P).
Proof. unfold quantifier_bound;cbn [subst_term];reflexivity. Qed.
Definition conditions P:=And (ArithmeticIteratedEnvironmentSetup.conditions (environments P))
 (And (ArithmeticHereditaryFacts.model (lookup_bound P) (completion_table P) (Succ (completion_bound P)) (lookup_table P) (Succ (lookup_bound P)))
 (And (ArithmeticCheckerFacts.model (bound P) (syntax_table P) (Succ (bound P)))
 (ArithmeticRawReplacementProgram.model (bound P) (syntax_table P) (Succ (bound P)) (raw_table P) (Succ (bound P))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticIteratedEnvironmentSetup.conditions_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticCheckerFacts.model_rename,ArithmeticRawReplacementProgram.model_rename,!lookup_bound_rename,!bound_rename;reflexivity. Qed.
Lemma conditions_subst P f : subst_formula f (conditions P)=conditions (subst_parameters f P).
Proof. unfold conditions;cbn [subst_formula];rewrite ArithmeticIteratedEnvironmentModelActions.conditions_subst,ArithmeticIteratedEnvironmentModelActions.hereditary_subst,ArithmeticHornModelSubstitution.original_model_subst,ArithmeticRawReplacementProgram.model_subst,!lookup_bound_subst,!bound_subst;reflexivity. Qed.
Definition environment_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticIteratedEnvironmentSetup.conditions (environments P)).
Proof. eapply and_left;exact H. Defined.
Definition lookup_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (lookup_bound P) (completion_table P) (Succ (completion_bound P)) (lookup_table P) (Succ (lookup_bound P))).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition output_model G P (H:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (bound P) (syntax_table P) (Succ (bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition raw_model G P (H:derives G (conditions P)) : derives G (ArithmeticRawReplacementProgram.model (bound P) (syntax_table P) (Succ (bound P)) (raw_table P) (Succ (bound P))).
Proof. eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition source_model G P (H:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (source_bound P) (source_table P) (Succ (source_bound P))).
Proof. exact (ArithmeticOffsetEnvironmentSetup.base_model G _ (ArithmeticIteratedEnvironmentSetup.offset_conditions G _ (environment_conditions G P H))). Defined.
Definition completion_model G P (H:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (completion_bound P) (completion_table P) (Succ (completion_bound P))).
Proof. exact (ArithmeticIteratedEnvironmentSetup.original_model G _ (environment_conditions G P H)). Defined.
Definition lookup_cover G P : derives G (Le (lookup_bound P) (bound P)).
Proof. apply extend_right. Defined.
Definition source_cover G P : derives G (Le (source_bound P) (bound P)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition environment_cover G P : derives G (Le (environment_bound P) (bound P)).
Proof. eapply transitive;[apply extend_right|eapply transitive;apply extend_left]. Defined.
Definition replacement_cover G P : derives G (Le (replacement_limit P) (bound P)).
Proof. eapply transitive;[apply extend_left|eapply transitive;apply extend_left]. Defined.
Definition completion_cover G P (H:derives G (conditions P)) : derives G (Le (completion_bound P) (bound P)).
Proof. eapply transitive;[exact (ArithmeticIteratedEnvironmentSetup.worker_cover G _ (environment_conditions G P H))|apply environment_cover]. Defined.
Definition lookup_environment_cover G P : derives G (Le (environment_bound P) (lookup_bound P)).
Proof. exact (call_field G (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [environment_bound P;environment_bound P;environment_bound P] 0). Defined.

End ArithmeticRawReplacementTotalSetup.
