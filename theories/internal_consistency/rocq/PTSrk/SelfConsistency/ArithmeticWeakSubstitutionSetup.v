(** Explicit fixed models for original single-substitution transport of WeakTarget. The only setup predicates are already defined finite models and numerical capacities; the constructed interchange setup is reused intact. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeCarrier ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
Module ArithmeticWeakSubstitutionSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Record parameters:=WeakSubstitutionParameters {
 interchange_setup:ArithmeticSubstitutionInterchangeSetup.parameters;
 src_aux:term;out_aux_bound:term;out_aux:term
}.
Definition map_parameters (f:term->term) P:=WeakSubstitutionParameters
 (ArithmeticSubstitutionInterchangeSetup.map_parameters f (interchange_setup P)) (f (src_aux P)) (f (out_aux_bound P)) (f (out_aux P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [interchange_setup src_aux out_aux_bound out_aux];f_equal;try apply H;apply ArithmeticSubstitutionInterchangeSetup.map_parameters_ext;exact H. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [interchange_setup src_aux out_aux_bound out_aux];rewrite ArithmeticSubstitutionInterchangeSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [interchange_setup src_aux out_aux_bound out_aux];rewrite ArithmeticSubstitutionInterchangeSetup.map_parameters_identity;reflexivity. Qed.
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
Definition src_bound P:=ArithmeticSubstitutionInterchangeSetup.source_bound (interchange_setup P).
Definition src_original P:=ArithmeticSubstitutionInterchangeSetup.source_table (interchange_setup P).
Definition out_bound P:=ArithmeticSubstitutionInterchangeSetup.output_bound (interchange_setup P).
Definition out_original P:=ArithmeticSubstitutionInterchangeSetup.output_table (interchange_setup P).
Lemma interchange_setup_rename P f : ArithmeticSubstitutionInterchangeSetup.rename_parameters f (interchange_setup P)=interchange_setup (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma interchange_setup_subst P f : ArithmeticSubstitutionInterchangeSetup.subst_parameters f (interchange_setup P)=interchange_setup (subst_parameters f P).
Proof. reflexivity. Qed.
Definition auxiliary_limit C:=Add C (query WeakTarget [C;C;C;C]).
Lemma auxiliary_limit_rename C f : rename_term f (auxiliary_limit C)=auxiliary_limit (rename_term f C).
Proof. unfold auxiliary_limit,query;cbn [rename_term];rewrite invoke_rename;reflexivity. Qed.
Lemma auxiliary_limit_subst C f : subst_term f (auxiliary_limit C)=auxiliary_limit (subst_term f C).
Proof. unfold auxiliary_limit,query;cbn [subst_term];rewrite invoke_subst;reflexivity. Qed.
Definition conditions P:=And (ArithmeticSubstitutionInterchangeSetup.conditions (interchange_setup P))
 (And (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P)))
 (And (ArithmeticNormalizedFacts.model (out_aux_bound P) (out_original P) (Succ (out_bound P)) (out_aux P) (Succ (out_aux_bound P)))
 (Le (auxiliary_limit (src_bound P)) (out_aux_bound P)))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof.
 lazymatch goal with |- _ = ?rhs => change
 (And (rename_formula f (ArithmeticSubstitutionInterchangeSetup.conditions (interchange_setup P)))
 (And (rename_formula f (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))))
 (And (rename_formula f (ArithmeticNormalizedFacts.model (out_aux_bound P) (out_original P) (Succ (out_bound P)) (out_aux P) (Succ (out_aux_bound P))))
 (Le (rename_term f (auxiliary_limit (src_bound P))) (rename_term f (out_aux_bound P))))) = rhs) end.
 rewrite ArithmeticSubstitutionInterchangeSetup.conditions_rename,interchange_setup_rename,!ArithmeticNormalizedFacts.model_rename,auxiliary_limit_rename;reflexivity. Qed.
Definition interchange_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticSubstitutionInterchangeSetup.conditions (interchange_setup P)).
Proof. exact (and_left _ _ _ H). Defined.
Definition source_auxiliary G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))).
Proof. exact (and_left _ _ _ (and_right _ _ _ H)). Defined.
Definition target_auxiliary G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (out_aux_bound P) (out_original P) (Succ (out_bound P)) (out_aux P) (Succ (out_aux_bound P))).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))). Defined.
Definition auxiliary_capacity G P (H:derives G (conditions P)) : derives G (Le (auxiliary_limit (src_bound P)) (out_aux_bound P)).
Proof. exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))). Defined.
Definition source_original G P (H:derives G (conditions P)) : derives G (model (src_bound P) (src_original P) (Succ (src_bound P))).
Proof. exact (ArithmeticSubstitutionInterchangeSetup.source_model G (interchange_setup P) (interchange_conditions G P H)). Defined.
Definition target_original G P (H:derives G (conditions P)) : derives G (model (out_bound P) (out_original P) (Succ (out_bound P))).
Proof. exact (ArithmeticSubstitutionInterchangeSetup.output_model G (interchange_setup P) (interchange_conditions G P H)). Defined.

End ArithmeticWeakSubstitutionSetup.
