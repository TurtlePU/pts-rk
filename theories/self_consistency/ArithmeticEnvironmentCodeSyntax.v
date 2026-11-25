(** Reuse the parameter record and the original EnvScope length. Its raw
    table field holds the hereditary model here; Map and EnvShift have the
    identical tuple slot, and a later wrapper supplies the raw-model bridge. *)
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
Module ArithmeticEnvironmentCodeSyntax.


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

Definition scoped P n l E:=ArithmeticHereditaryFacts.fact (raw_table P) (Succ (raw_bound P)) ArithmeticHereditaryProgram.EnvScope [n;l;E].
Definition output P K e l F:=ArithmeticEnvironmentCodeBudget.result (entry_bound P) K e l F.
Definition models P K:=And (ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P)))
 (And (ArithmeticTermNodesProgram.model (node_bound P) (node_table P))
 (And (ArithmeticHereditaryFacts.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)))
 (And (ArithmeticEnvironmentNodesProgram.model (list_bound P) (node_bound P) (node_table P) (list_table P))
 (Le (ArithmeticNumericEnvelopes.head_limit K) (syntax_bound P))))).
Lemma models_rename P K f : rename_formula f (models P K)=models (rename_parameters f P) (rename_term f K).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticTermNodesProgram.model_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticEnvironmentNodesProgram.model_rename,ArithmeticNumericEnvelopes.head_limit_rename;reflexivity. Qed.
Definition original_model G P K (HM:derives G (models P K)) : derives G (ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))).
Proof. eapply and_left;exact HM. Defined.
Definition counter_model G P K (HM:derives G (models P K)) : derives G (ArithmeticTermNodesProgram.model (node_bound P) (node_table P)).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition environment_model G P K (HM:derives G (models P K)) : derives G (ArithmeticHereditaryFacts.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition entries_model G P K (HM:derives G (models P K)) : derives G (ArithmeticEnvironmentNodesProgram.model (list_bound P) (node_bound P) (node_table P) (list_table P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition numeral_capacity G P K (HM:derives G (models P K)) : derives G (Le (ArithmeticNumericEnvelopes.head_limit K) (syntax_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Lemma scoped_rename P n l E f : rename_formula f (scoped P n l E)=scoped (rename_parameters f P) (rename_term f n) (rename_term f l) (rename_term f E).
Proof. unfold scoped;rewrite ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma scoped_subst P n l E f : subst_formula f (scoped P n l E)=scoped (subst_parameters f P) (subst_term f n) (subst_term f l) (subst_term f E).
Proof. unfold scoped,ArithmeticHereditaryFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma output_rename P K e l F f : rename_formula f (output P K e l F)=output (rename_parameters f P) (rename_term f K) (rename_term f e) (rename_term f l) (rename_term f F).
Proof. unfold output;rewrite ArithmeticEnvironmentCodeBudget.result_rename;reflexivity. Qed.
Lemma output_subst P K e l F f : subst_formula f (output P K e l F)=output (subst_parameters f P) (subst_term f K) (subst_term f e) (subst_term f l) (subst_term f F).
Proof. unfold output;rewrite ArithmeticEnvironmentCodeBudget.result_subst;reflexivity. Qed.
Definition point P K e E n l F:=Imp (scoped P n l E) (Imp (listed P E)
 (Imp (mapped P E F) (Imp (Le (Add n (entry_bound P)) K) (Imp (envelope e E) (output P K e l F))))).
Definition at_code P K e E:=alls 3 (raw_bound P) (point (up_parameters 3 P) (up 3 K) (up 3 e) (up 3 E) (Var 2) (Var 1) (Var 0)).
Definition property P K e:=at_code (rename_parameters Datatypes.S P) (shift_term K) (shift_term e) (Var 0).
Lemma point_bounded P K e E n l F : bounded (point P K e E n l F).
Proof. apply bounded_imp;[apply ArithmeticHereditaryFacts.fact_bounded|apply bounded_imp;[apply ArithmeticEnvironmentNodesProgram.fact_bounded|apply bounded_imp;[apply ArithmeticRawReplacementProgram.fact_bounded|apply bounded_imp;[constructor|apply bounded_imp;constructor]]]]. Qed.
Lemma at_bounded P K e E : bounded (at_code P K e E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P K e E n l F f : rename_formula f (point P K e E n l F)=point (rename_parameters f P) (rename_term f K) (rename_term f e) (rename_term f E) (rename_term f n) (rename_term f l) (rename_term f F).
Proof. unfold point;cbn [rename_formula];rewrite scoped_rename,listed_rename,mapped_rename,envelope_rename,output_rename;reflexivity. Qed.
Lemma point_subst P K e E n l F f : subst_formula f (point P K e E n l F)=point (subst_parameters f P) (subst_term f K) (subst_term f e) (subst_term f E) (subst_term f n) (subst_term f l) (subst_term f F).
Proof. unfold point;cbn [subst_formula];rewrite scoped_subst,listed_subst,mapped_subst,output_subst;reflexivity. Qed.
Lemma at_rename P K e E f : rename_formula f (at_code P K e E)=at_code (rename_parameters f P) (rename_term f K) (rename_term f e) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P K e E f : subst_formula f (at_code P K e E)=at_code (subst_parameters f P) (subst_term f K) (subst_term f e) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P K e E : inst E (property P K e)=at_code P K e E.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P K e f : rename_formula (lift_rename f) (property P K e)=property (rename_parameters f P) (rename_term f K) (rename_term f e).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P K e : past (property P K e)=before (property (rename_parameters Datatypes.S P) (shift_term K) (shift_term e)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P K e E D (HP:derives G (before (property P K e) E)) (HD:derives G (Le (Succ D) E)) : derives G (at_code P K e D).
Proof. pose proof (use_row G _ E D HP HD) as A;rewrite property_inst in A;exact A. Defined.
Definition use_at G P K e E n l F (HP:derives G (at_code P K e E))
 (HS:derives G (scoped P n l E)) (HL:derives G (listed P E)) (HF:derives G (mapped P E F))
 (HK:derives G (Le (Add n (entry_bound P)) K)) (HE:derives G (envelope e E)) : derives G (output P K e l F).
Proof.
 pose (f:=fun z=>match z with 0=>F|1=>l|_=>n end).
 assert (HB:forall z,z<3->derives G (Le (f z) (raw_bound P))).
 { intros [|[|[|z]]] Hz;try lia;unfold f;apply reflects;
 [exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map) [E;F] 1 HF)|
 exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;l;E] 1 HS)|
 exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;l;E] 0 HS)]. }
 pose proof (assigned 3 G (raw_bound P) _ f HB HP) as A;rewrite point_subst,parameters_assign,!assign_up in A.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ A HS) HL) HF) HK) HE).
Defined.
End ArithmeticEnvironmentCodeSyntax.
