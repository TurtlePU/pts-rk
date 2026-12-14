(** Fixed input/output finite models for raw WeakTarget transport. The public beta law is already proved independently; the bounded induction below does not include that unbounded law in its invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawInterchangeModelSyntax ArithmeticRawInterchangePublicSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
Module ArithmeticRawWeakSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Record parameters:=RawWeakParameters {
 total:ArithmeticRawReplacementTotalSetup.parameters;
 input_bound:term;
 input_table:term;
 input_aux:term;
 completion_table:term;
 output_aux:term
}.
Definition map_parameters (f:term->term) P:=RawWeakParameters
 (ArithmeticRawReplacementTotalSetup.map_parameters f (total P)) (f (input_bound P)) (f (input_table P)) (f (input_aux P)) (f (completion_table P)) (f (output_aux P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [total input_bound input_table input_aux completion_table output_aux];rewrite !H;f_equal;apply ArithmeticRawReplacementTotalSetup.map_parameters_ext;exact H. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [total input_bound input_table input_aux completion_table output_aux];rewrite ArithmeticRawReplacementTotalSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [total input_bound input_table input_aux completion_table output_aux];rewrite ArithmeticRawReplacementTotalSetup.map_parameters_identity;reflexivity. Qed.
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
Definition completion_bound P:=ArithmeticRawInterchangeModelSyntax.completion_size (total P).
Definition output_bound P:=Add (bound P) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [bound P;bound P;bound P;bound P]).
Definition range P:=Add (input_bound P) (bound P).
Lemma bound_rename P f : rename_term f (bound P)=bound (rename_parameters f P).
Proof. unfold bound;cbn [rename_term];rewrite ?invoke_rename,!ArithmeticRawReplacementTotalSetup.bound_rename;reflexivity. Qed.
Lemma bound_subst P f : subst_term f (bound P)=bound (subst_parameters f P).
Proof. unfold bound;cbn [subst_term];rewrite ?invoke_subst,!ArithmeticRawReplacementTotalSetup.bound_subst;reflexivity. Qed.
Lemma completion_bound_rename P f : rename_term f (completion_bound P)=completion_bound (rename_parameters f P).
Proof. unfold completion_bound;cbn [rename_term];rewrite ?invoke_rename,!ArithmeticRawInterchangeModelSyntax.completion_size_rename;reflexivity. Qed.
Lemma completion_bound_subst P f : subst_term f (completion_bound P)=completion_bound (subst_parameters f P).
Proof. unfold completion_bound;cbn [subst_term];rewrite ?invoke_subst,!ArithmeticRawInterchangeModelSyntax.completion_size_subst;reflexivity. Qed.
Lemma output_bound_rename P f : rename_term f (output_bound P)=output_bound (rename_parameters f P).
Proof. unfold output_bound,ArithmeticNormalizedProgram.query;cbn [rename_term];rewrite ?invoke_rename,!bound_rename;reflexivity. Qed.
Lemma output_bound_subst P f : subst_term f (output_bound P)=output_bound (subst_parameters f P).
Proof. unfold output_bound,ArithmeticNormalizedProgram.query;cbn [subst_term];rewrite ?invoke_subst,!bound_subst;reflexivity. Qed.
Lemma range_rename P f : rename_term f (range P)=range (rename_parameters f P).
Proof. unfold range;cbn [rename_term];rewrite ?invoke_rename,!bound_rename;reflexivity. Qed.
Lemma range_subst P f : subst_term f (range P)=range (subst_parameters f P).
Proof. unfold range;cbn [subst_term];rewrite ?invoke_subst,!bound_subst;reflexivity. Qed.
Definition conditions P:=And (ArithmeticRawReplacementTotalSetup.conditions (total P)) (And (ArithmeticCheckerFacts.model (input_bound P) (input_table P) (Succ (input_bound P))) (And (ArithmeticNormalizedFacts.model (input_bound P) (input_table P) (Succ (input_bound P)) (input_aux P) (Succ (input_bound P))) (And (Le (input_bound P) (ArithmeticRawReplacementTotalSetup.source_bound (total P))) (And (Le (invoke Scope [input_bound P;input_bound P]) (ArithmeticRawReplacementTotalSetup.source_bound (total P))) (And (ArithmeticRawInterchangeModelSyntax.completion (total P) (completion_table P)) (And (ArithmeticRawInterchangePublicSyntax.law (total P) (input_bound P) (input_table P) (completion_table P)) (ArithmeticNormalizedFacts.model (output_bound P) (completion_table P) (Succ (completion_bound P)) (output_aux P) (Succ (output_bound P))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticRawReplacementTotalSetup.conditions_rename,ArithmeticCheckerFacts.model_rename,!ArithmeticNormalizedFacts.model_rename,invoke_rename,ArithmeticRawInterchangeModelSyntax.completion_rename,ArithmeticRawInterchangePublicSyntax.law_rename,!output_bound_rename;cbn [rename_term];rewrite ?output_bound_rename,?completion_bound_rename;reflexivity. Qed.
Definition total_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticRawReplacementTotalSetup.conditions (total P)).
Proof. eapply and_left;exact H. Defined.
Definition input_model G P (H:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (input_bound P) (input_table P) (Succ (input_bound P))).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition input_normalized G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (input_bound P) (input_table P) (Succ (input_bound P)) (input_aux P) (Succ (input_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition input_cover G P (H:derives G (conditions P)) : derives G (Le (input_bound P) (ArithmeticRawReplacementTotalSetup.source_bound (total P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition scope_cover G P (H:derives G (conditions P)) : derives G (Le (invoke Scope [input_bound P;input_bound P]) (ArithmeticRawReplacementTotalSetup.source_bound (total P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition completion_model G P (H:derives G (conditions P)) : derives G (ArithmeticRawInterchangeModelSyntax.completion (total P) (completion_table P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition beta_law G P (H:derives G (conditions P)) : derives G (ArithmeticRawInterchangePublicSyntax.law (total P) (input_bound P) (input_table P) (completion_table P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition output_normalized G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (output_bound P) (completion_table P) (Succ (completion_bound P)) (output_aux P) (Succ (output_bound P))).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.

End ArithmeticRawWeakSetup.
