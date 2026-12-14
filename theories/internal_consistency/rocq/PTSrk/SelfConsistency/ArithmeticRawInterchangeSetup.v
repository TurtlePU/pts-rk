(** Fixed raw-totality and renaming models for substitution interchange. The only additional requirements are an actual original input model and explicit numerical source/scope bounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticHereditaryNaturalitySetup.
Module ArithmeticRawInterchangeSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Record parameters:=RawInterchangeParameters {
 total:ArithmeticRawReplacementTotalSetup.parameters;
 input_bound:term;
 input_table:term;
 worker_table:term;
 completion_bound:term;
 completion_table:term;
 map_bound:term;
 map_table:term;
 lookup_bound:term;
 lookup_table:term
}.
Definition map_parameters (f:term->term) P:=RawInterchangeParameters
 (ArithmeticRawReplacementTotalSetup.map_parameters f (total P)) (f (input_bound P)) (f (input_table P)) (f (worker_table P)) (f (completion_bound P)) (f (completion_table P)) (f (map_bound P)) (f (map_table P)) (f (lookup_bound P)) (f (lookup_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [total input_bound input_table worker_table completion_bound completion_table map_bound map_table lookup_bound lookup_table];rewrite !H;f_equal;apply ArithmeticRawReplacementTotalSetup.map_parameters_ext;exact H. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [total input_bound input_table worker_table completion_bound completion_table map_bound map_table lookup_bound lookup_table];rewrite ArithmeticRawReplacementTotalSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [total input_bound input_table worker_table completion_bound completion_table map_bound map_table lookup_bound lookup_table];rewrite ArithmeticRawReplacementTotalSetup.map_parameters_identity;reflexivity. Qed.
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
Definition bound P:=ArithmeticRawReplacementTotalSetup.bound (total P).
Definition syntax_table P:=ArithmeticRawReplacementTotalSetup.syntax_table (total P).
Definition raw_table P:=ArithmeticRawReplacementTotalSetup.raw_table (total P).
Lemma bound_rename P rho : rename_term rho (bound P)=bound (rename_parameters rho P).
Proof. unfold bound;rewrite ArithmeticRawReplacementTotalSetup.bound_rename;reflexivity. Qed.
Lemma bound_subst P rho : subst_term rho (bound P)=bound (subst_parameters rho P).
Proof. unfold bound;rewrite ArithmeticRawReplacementTotalSetup.bound_subst;reflexivity. Qed.
Definition naturality P:=ArithmeticHereditaryNaturalitySetup.HereditaryNaturalityParameters (bound P) (bound P) (completion_bound P) (map_bound P)
 (syntax_table P) (worker_table P) (completion_table P) (map_table P) (lookup_bound P) (lookup_table P).
Lemma naturality_rename P rho : ArithmeticHereditaryNaturalitySetup.rename_parameters rho (naturality P)=naturality (rename_parameters rho P).
Proof. unfold naturality,ArithmeticHereditaryNaturalitySetup.rename_parameters,ArithmeticHereditaryNaturalitySetup.map_parameters;cbn [ArithmeticHereditaryNaturalitySetup.syntax_bound ArithmeticHereditaryNaturalitySetup.worker_bound ArithmeticHereditaryNaturalitySetup.completion_bound ArithmeticHereditaryNaturalitySetup.map_bound ArithmeticHereditaryNaturalitySetup.syntax_table ArithmeticHereditaryNaturalitySetup.worker_table ArithmeticHereditaryNaturalitySetup.completion_table ArithmeticHereditaryNaturalitySetup.map_table ArithmeticHereditaryNaturalitySetup.lookup_bound ArithmeticHereditaryNaturalitySetup.lookup_table];rewrite bound_rename;reflexivity. Qed.
Lemma naturality_subst P rho : ArithmeticHereditaryNaturalitySetup.subst_parameters rho (naturality P)=naturality (subst_parameters rho P).
Proof. unfold naturality,ArithmeticHereditaryNaturalitySetup.subst_parameters,ArithmeticHereditaryNaturalitySetup.map_parameters;cbn [ArithmeticHereditaryNaturalitySetup.syntax_bound ArithmeticHereditaryNaturalitySetup.worker_bound ArithmeticHereditaryNaturalitySetup.completion_bound ArithmeticHereditaryNaturalitySetup.map_bound ArithmeticHereditaryNaturalitySetup.syntax_table ArithmeticHereditaryNaturalitySetup.worker_table ArithmeticHereditaryNaturalitySetup.completion_table ArithmeticHereditaryNaturalitySetup.map_table ArithmeticHereditaryNaturalitySetup.lookup_bound ArithmeticHereditaryNaturalitySetup.lookup_table];rewrite bound_subst;reflexivity. Qed.
Definition conditions P:=And (ArithmeticRawReplacementTotalSetup.conditions (total P))
 (And (ArithmeticHereditaryNaturalitySetup.conditions (naturality P))
 (And (ArithmeticCheckerFacts.model (input_bound P) (input_table P) (Succ (input_bound P)))
 (And (Le (input_bound P) (ArithmeticRawReplacementTotalSetup.source_bound (total P)))
 (Le (invoke Scope [input_bound P;input_bound P]) (ArithmeticRawReplacementTotalSetup.source_bound (total P)))))).
Lemma conditions_rename P rho : rename_formula rho (conditions P)=conditions (rename_parameters rho P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticRawReplacementTotalSetup.conditions_rename,ArithmeticHereditaryNaturalitySetup.conditions_rename,naturality_rename,ArithmeticCheckerFacts.model_rename,invoke_rename;reflexivity. Qed.
Definition total_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticRawReplacementTotalSetup.conditions (total P)).
Proof. eapply and_left;exact H. Defined.
Definition naturality_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryNaturalitySetup.conditions (naturality P)).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition input_model G P (H:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (input_bound P) (input_table P) (Succ (input_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition input_cover G P (H:derives G (conditions P)) : derives G (Le (input_bound P) (ArithmeticRawReplacementTotalSetup.source_bound (total P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition scope_cover G P (H:derives G (conditions P)) : derives G (Le (invoke Scope [input_bound P;input_bound P]) (ArithmeticRawReplacementTotalSetup.source_bound (total P))).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.

End ArithmeticRawInterchangeSetup.
