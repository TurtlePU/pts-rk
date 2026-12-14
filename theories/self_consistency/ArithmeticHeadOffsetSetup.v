(** Fixed source and offset models for counted head transport. The weak-input carrier includes the proved scope bound of the original source. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakOffsetSetup ArithmeticScopeCarrier ArithmeticNormalizedFacts.
Module ArithmeticHeadOffsetSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Record parameters:=HeadOffsetParameters {
 weak_setup:ArithmeticWeakOffsetSetup.parameters;
 source_bound:term;source_table:term;source_aux:term
}.
Definition map_parameters (f:term->term) P:=HeadOffsetParameters
 (ArithmeticWeakOffsetSetup.map_parameters f (weak_setup P)) (f (source_bound P)) (f (source_table P)) (f (source_aux P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [weak_setup source_bound source_table source_aux];f_equal;try apply H;apply ArithmeticWeakOffsetSetup.map_parameters_ext;exact H. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [weak_setup source_bound source_table source_aux];rewrite ArithmeticWeakOffsetSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [weak_setup source_bound source_table source_aux];rewrite ArithmeticWeakOffsetSetup.map_parameters_identity;reflexivity. Qed.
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
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply rename_shift. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply lift_shift. Qed.
Definition input_bound P:=ArithmeticWeakOffsetSetup.src_bound (weak_setup P).
Definition input_table P:=ArithmeticWeakOffsetSetup.src_original (weak_setup P).
Definition input_aux P:=ArithmeticWeakOffsetSetup.src_aux (weak_setup P).
Definition offset_bound P:=ArithmeticWeakOffsetSetup.offset_bound (weak_setup P).
Definition offset_table P:=ArithmeticWeakOffsetSetup.offset_table (weak_setup P).
Definition out_aux_bound P:=ArithmeticWeakOffsetSetup.out_aux_bound (weak_setup P).
Definition out_aux P:=ArithmeticWeakOffsetSetup.out_aux (weak_setup P).
Lemma weak_rename P f : ArithmeticWeakOffsetSetup.rename_parameters f (weak_setup P)=weak_setup (rename_parameters f P).
Proof. reflexivity. Qed.
Definition conditions P:=And (ArithmeticWeakOffsetSetup.conditions (weak_setup P))
 (And (model (source_bound P) (source_table P) (Succ (source_bound P)))
 (And (ArithmeticNormalizedFacts.model (source_bound P) (source_table P) (Succ (source_bound P)) (source_aux P) (Succ (source_bound P)))
 (Le (ArithmeticScopeCarrier.scope_limit (source_bound P)) (input_bound P)))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof.
 lazymatch goal with |- _ = ?rhs => change
 (And (rename_formula f (ArithmeticWeakOffsetSetup.conditions (weak_setup P)))
 (And (rename_formula f (model (source_bound P) (source_table P) (Succ (source_bound P))))
 (And (rename_formula f (ArithmeticNormalizedFacts.model (source_bound P) (source_table P) (Succ (source_bound P)) (source_aux P) (Succ (source_bound P))))
 (Le (rename_term f (ArithmeticScopeCarrier.scope_limit (source_bound P))) (rename_term f (input_bound P))))) = rhs) end.
 rewrite ArithmeticWeakOffsetSetup.conditions_rename,weak_rename,model_rename,ArithmeticNormalizedFacts.model_rename;cbn [rename_term];rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Definition weak_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticWeakOffsetSetup.conditions (weak_setup P)).
Proof. exact (and_left _ _ _ H). Defined.
Definition source_model G P (H:derives G (conditions P)) : derives G (model (source_bound P) (source_table P) (Succ (source_bound P))).
Proof. exact (and_left _ _ _ (and_right _ _ _ H)). Defined.
Definition source_auxiliary G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (source_bound P) (source_table P) (Succ (source_bound P)) (source_aux P) (Succ (source_bound P))).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))). Defined.
Definition scope_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (source_bound P)) (input_bound P)).
Proof. exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))). Defined.
Definition input_model G P (H:derives G (conditions P)) : derives G (model (input_bound P) (input_table P) (Succ (input_bound P))).
Proof. exact (ArithmeticWeakOffsetSetup.source_original G (weak_setup P) (weak_conditions G P H)). Defined.

End ArithmeticHeadOffsetSetup.
