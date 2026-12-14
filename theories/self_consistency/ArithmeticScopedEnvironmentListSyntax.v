(** Forget the length field of the original EnvScope certificate into
    the existing generic Scope-list invariant, at the same carrier. This lets
    initial count construction be shared without a duplicate count induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementProgram ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors ArithmeticScopedNodeWitness.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeBudget ArithmeticRawExponentBudget
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeSyntax ArithmeticNumeralDeductions.
Module ArithmeticScopedEnvironmentListSyntax.



Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.

Import ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticEnvironmentCodeSyntax.ArithmeticEnvironmentCodeSyntax.

Definition output P Q n E:=ArithmeticEnvironmentInvariantProgram.fact Q (Succ (raw_bound P)) n E.
Definition models P Q:=And
 (ArithmeticHereditaryFacts.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)))
 (ArithmeticEnvironmentInvariantProgram.model Scope (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (raw_bound P))).
Lemma models_rename P Q f : rename_formula f (models P Q)=models (rename_parameters f P) (rename_term f Q).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.model_rename,ArithmeticEnvironmentInvariantProgram.model_rename;reflexivity. Qed.
Definition source_model G P Q (HM:derives G (models P Q)) : derives G (ArithmeticHereditaryFacts.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))).
Proof. eapply and_left;exact HM. Defined.
Definition target_model G P Q (HM:derives G (models P Q)) : derives G (ArithmeticEnvironmentInvariantProgram.model Scope (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (raw_bound P))).
Proof. eapply and_right;exact HM. Defined.
Lemma output_rename P Q n E f : rename_formula f (output P Q n E)=output (rename_parameters f P) (rename_term f Q) (rename_term f n) (rename_term f E).
Proof. unfold output;rewrite ArithmeticEnvironmentInvariantProgram.fact_rename;reflexivity. Qed.
Lemma output_subst P Q n E f : subst_formula f (output P Q n E)=output (subst_parameters f P) (subst_term f Q) (subst_term f n) (subst_term f E).
Proof. unfold output;rewrite ArithmeticEnvironmentInvariantProgram.fact_subst;reflexivity. Qed.
Definition output_equal G P Q n m E F (HN:derives G (Eq n m)) (HE:derives G (Eq E F))
 (HO:derives G (output P Q n E)) : derives G (output P Q m F).
Proof. eapply ArithmeticCheckerFacts.two_equal;[exact HN|exact HE|exact HO]. Defined.
Definition query_bound G n l E : derives G (Le (ArithmeticEnvironmentInvariantProgram.query n E)
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E])).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone.
 - apply ArithmeticNumeralDeductions.order;cbn;lia.
 - apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition target_head G P n l E (HS:derives G (scoped P n l E)) : derives G (Le (ArithmeticEnvironmentInvariantProgram.query n E) (raw_bound P)).
Proof. eapply transitive;[apply query_bound|apply reflects;eapply and_left;exact HS]. Defined.
Definition point P Q E n l:=Imp (scoped P n l E) (output P Q n E).
Definition at_code P Q E:=alls 2 (raw_bound P) (point (up_parameters 2 P) (up 2 Q) (up 2 E) (Var 1) (Var 0)).
Definition property P Q:=at_code (rename_parameters Datatypes.S P) (shift_term Q) (Var 0).
Lemma at_bounded P Q E : bounded (at_code P Q E).
Proof. apply alls_bounded,bounded_imp;[apply ArithmeticHereditaryFacts.fact_bounded|apply ArithmeticEnvironmentInvariantProgram.fact_bounded]. Qed.
Lemma point_rename P Q E n l f : rename_formula f (point P Q E n l)=point (rename_parameters f P) (rename_term f Q) (rename_term f E) (rename_term f n) (rename_term f l).
Proof. unfold point;cbn [rename_formula];rewrite scoped_rename,output_rename;reflexivity. Qed.
Lemma point_subst P Q E n l f : subst_formula f (point P Q E n l)=point (subst_parameters f P) (subst_term f Q) (subst_term f E) (subst_term f n) (subst_term f l).
Proof. unfold point;cbn [subst_formula];rewrite scoped_subst,output_subst;reflexivity. Qed.
Lemma at_rename P Q E f : rename_formula f (at_code P Q E)=at_code (rename_parameters f P) (rename_term f Q) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P Q E f : subst_formula f (at_code P Q E)=at_code (subst_parameters f P) (subst_term f Q) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P Q E : inst E (property P Q)=at_code P Q E.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P Q f : rename_formula (lift_rename f) (property P Q)=property (rename_parameters f P) (rename_term f Q).
Proof. unfold property;rewrite at_rename,parameters_shift,rename_shift;reflexivity. Qed.
Lemma past_property P Q : past (property P Q)=before (property (rename_parameters Datatypes.S P) (shift_term Q)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P Q E D (HP:derives G (before (property P Q) E)) (HD:derives G (Le (Succ D) E)) : derives G (at_code P Q D).
Proof. pose proof (use_row G _ E D HP HD) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G P Q E n l (HP:derives G (at_code P Q E)) (HS:derives G (scoped P n l E)) : derives G (output P Q n E).
Proof.
 pose (f:=fun z=>match z with 0=>l|_=>n end).
 assert (HB:forall z,z<2->derives G (Le (f z) (raw_bound P))).
 { intros [|[|z]] Hz;try lia;unfold f;apply reflects;
 [exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;l;E] 1 HS)|
 exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;l;E] 0 HS)]. }
 pose proof (assigned 2 G (raw_bound P) _ f HB HP) as H;rewrite point_subst,parameters_assign,!assign_up in H;exact (imp_elim _ _ _ H HS).
Defined.
End ArithmeticScopedEnvironmentListSyntax.
