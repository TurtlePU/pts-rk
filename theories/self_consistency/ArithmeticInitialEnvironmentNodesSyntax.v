(** Initial entry-count witnesses follow from the original scoped-list
    invariant and an input numeric bound. The shared parameter record stores
    the scoped-list model in its raw fields here; no raw-operation model is
    assumed by this initialization interface. *)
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
Module ArithmeticInitialEnvironmentNodesSyntax.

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

Definition source P n E:=ArithmeticEnvironmentInvariantProgram.fact (raw_table P) (Succ (raw_bound P)) n E.
Definition models P:=And
 (ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P)))
 (And (ArithmeticTermNodesProgram.model (node_bound P) (node_table P))
 (And (ArithmeticEnvironmentInvariantProgram.model Scope (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)))
 (And (ArithmeticEnvironmentNodesProgram.model (list_bound P) (node_bound P) (node_table P) (list_table P))
 (And (Le (ArithmeticTermNodesBounds.limit (syntax_bound P)) (node_bound P))
 (Le (ArithmeticEnvironmentNodesProgram.query (entry_bound P) (raw_bound P)) (list_bound P)))))).
Lemma models_rename P f : rename_formula f (models P)=models (rename_parameters f P).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticTermNodesProgram.model_rename,ArithmeticEnvironmentInvariantProgram.model_rename,ArithmeticEnvironmentNodesProgram.model_rename,ArithmeticTermNodesBounds.limit_rename,ArithmeticEnvironmentNodesProgram.query_rename;reflexivity. Qed.
Definition original_model G P (HM:derives G (models P)) : derives G (ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))).
Proof. eapply and_left;exact HM. Defined.
Definition counter_model G P (HM:derives G (models P)) : derives G (ArithmeticTermNodesProgram.model (node_bound P) (node_table P)).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition source_model G P (HM:derives G (models P)) : derives G (ArithmeticEnvironmentInvariantProgram.model Scope (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_model G P (HM:derives G (models P)) : derives G (ArithmeticEnvironmentNodesProgram.model (list_bound P) (node_bound P) (node_table P) (list_table P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition counter_capacity G P (HM:derives G (models P)) : derives G (Le (ArithmeticTermNodesBounds.limit (syntax_bound P)) (node_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_capacity G P (HM:derives G (models P)) : derives G (Le (ArithmeticEnvironmentNodesProgram.query (entry_bound P) (raw_bound P)) (list_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Lemma source_rename P n E f : rename_formula f (source P n E)=source (rename_parameters f P) (rename_term f n) (rename_term f E).
Proof. unfold source;rewrite ArithmeticEnvironmentInvariantProgram.fact_rename;reflexivity. Qed.
Lemma source_subst P n E f : subst_formula f (source P n E)=source (subst_parameters f P) (subst_term f n) (subst_term f E).
Proof. unfold source;rewrite ArithmeticEnvironmentInvariantProgram.fact_subst;reflexivity. Qed.
Definition point P E n:=Imp (source P n E) (Imp (Le E (entry_bound P)) (listed P E)).
Definition at_code P E:=alls 1 (raw_bound P) (point (up_parameters 1 P) (up 1 E) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P E n : bounded (point P E n).
Proof. apply bounded_imp;[apply ArithmeticEnvironmentInvariantProgram.fact_bounded|apply bounded_imp;[constructor|apply ArithmeticEnvironmentNodesProgram.fact_bounded]]. Qed.
Lemma at_bounded P E : bounded (at_code P E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P E n f : rename_formula f (point P E n)=point (rename_parameters f P) (rename_term f E) (rename_term f n).
Proof. unfold point;cbn [rename_formula];rewrite source_rename,listed_rename;reflexivity. Qed.
Lemma point_subst P E n f : subst_formula f (point P E n)=point (subst_parameters f P) (subst_term f E) (subst_term f n).
Proof. unfold point;cbn [subst_formula];rewrite source_subst,listed_subst;reflexivity. Qed.
Lemma at_rename P E f : rename_formula f (at_code P E)=at_code (rename_parameters f P) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P E f : subst_formula f (at_code P E)=at_code (subst_parameters f P) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P E : inst E (property P)=at_code P E.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P E D (HP:derives G (before (property P) E)) (HD:derives G (Le (Succ D) E)) : derives G (at_code P D).
Proof. pose proof (use_row G _ E D HP HD) as K;rewrite property_inst in K;exact K. Defined.
Definition use_at G P E n (HP:derives G (at_code P E))
 (HS:derives G (source P n E)) (HB:derives G (Le E (entry_bound P))) : derives G (listed P E).
Proof.
 pose (f:=fun _ : nat=>n).
 assert (HN:forall z,z<1->derives G (Le (f z) (raw_bound P))).
 { intros z Hz;unfold f;apply reflects;exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) Context [n;E] 0 HS). }
 pose proof (assigned 1 G (raw_bound P) _ f HN HP) as K;rewrite point_subst,parameters_assign,assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ K HS) HB).
Defined.
Definition target_head G P n E (HM:derives G (models P)) (HS:derives G (source P n E)) :
 derives G (Le (ArithmeticEnvironmentNodesProgram.query (entry_bound P) E) (list_bound P)).
Proof.
 eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|]|exact (target_capacity G P HM)].
 apply reflects;exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) Context [n;E] 1 HS).
Defined.
End ArithmeticInitialEnvironmentNodesSyntax.
