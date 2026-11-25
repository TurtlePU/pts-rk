(** Scope preservation for an actual environment map at fixed carriers.
    The new EnvScope head bound is explicit. Entry Scope capacity is a numeric
    inequality between the raw carrier and the syntax checker carrier. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShiftScope ArithmeticHereditaryConstructors.
Module ArithmeticEnvironmentMapScopeSyntax.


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

Definition models P:=And (ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P)))
 (And (ArithmeticHereditaryFacts.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)))
 (Le (invoke Scope [raw_bound P;raw_bound P]) (syntax_bound P))).
Lemma models_rename P f : rename_formula f (models P)=models (rename_parameters f P).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticHereditaryFacts.model_rename,invoke_rename;reflexivity. Qed.
Definition original_model G P (HM:derives G (models P)) : derives G (ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))).
Proof. eapply and_left;exact HM. Defined.
Definition environment_model G P (HM:derives G (models P)) : derives G (ArithmeticHereditaryFacts.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition scope_capacity G P (HM:derives G (models P)) : derives G (Le (invoke Scope [raw_bound P;raw_bound P]) (syntax_bound P)).
Proof. eapply and_right;eapply and_right;exact HM. Defined.
Definition head n l F:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [Succ n;l;F].
Definition output P n l F:=scoped P (Succ n) l F.
Lemma head_rename n l F f : rename_term f (head n l F)=head (rename_term f n) (rename_term f l) (rename_term f F).
Proof. unfold head,ArithmeticHereditaryProgram.query;rewrite invoke_rename;reflexivity. Qed.
Lemma head_subst n l F f : subst_term f (head n l F)=head (subst_term f n) (subst_term f l) (subst_term f F).
Proof. unfold head,ArithmeticHereditaryProgram.query;rewrite invoke_subst;reflexivity. Qed.
Lemma output_rename P n l F f : rename_formula f (output P n l F)=output (rename_parameters f P) (rename_term f n) (rename_term f l) (rename_term f F).
Proof. unfold output;rewrite scoped_rename;reflexivity. Qed.
Lemma output_subst P n l F f : subst_formula f (output P n l F)=output (subst_parameters f P) (subst_term f n) (subst_term f l) (subst_term f F).
Proof. unfold output;rewrite scoped_subst;reflexivity. Qed.
Definition output_equal G P n m l k F D (HN:derives G (Eq n m)) (HL:derives G (Eq l k)) (HF:derives G (Eq F D))
 (HO:derives G (output P n l F)) : derives G (output P m k D).
Proof. eapply ArithmeticFactTransport.transport;[|exact HO].
 split;[apply successor;exact HN|split;[exact HL|split;[exact HF|exact tt]]]. Defined.
Definition head_equal G P n m l k F D (HN:derives G (Eq n m)) (HL:derives G (Eq l k)) (HF:derives G (Eq F D))
 (HO:derives G (Le (head n l F) (raw_bound P))) : derives G (Le (head m k D) (raw_bound P)).
Proof. eapply left_equality;[|exact HO].
 apply ArithmeticFactTransport.call_equal;split;[apply successor;exact HN|split;[exact HL|split;[exact HF|exact tt]]]. Defined.
Definition head_tail G n l D u : derives G (Le (head n l D) (head n (Succ l) (binary GExtend D u))).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[apply successor_right,reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[apply forget_successor,first_bound|apply reflexive]]]]. Defined.
Definition entry_head G P n l F u (HM:derives G (models P)) (HC:derives G (Le (head n l F) (raw_bound P)))
 (HU:derives G (Le u F)) : derives G (Le (invoke Scope [Succ n;u]) (syntax_bound P)).
Proof. eapply transitive;[|exact (scope_capacity G P HM)].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[|apply ArithmeticStructuralCallBounds.pair_monotone;[|apply reflexive]]].
 - eapply transitive;[exact (call_field G (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Succ n;l;F] 0)|exact HC].
 - eapply transitive;[exact HU|eapply transitive;[exact (call_field G (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Succ n;l;F] 2)|exact HC]].
Defined.
Definition point P E n l F:=Imp (scoped P n l E) (Imp (mapped P E F) (Imp (Le (head n l F) (raw_bound P)) (output P n l F))).
Definition at_code P E:=alls 3 (raw_bound P) (point (up_parameters 3 P) (up 3 E) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P E n l F : bounded (point P E n l F).
Proof. apply bounded_imp;[apply ArithmeticHereditaryFacts.fact_bounded|apply bounded_imp;[apply ArithmeticRawReplacementProgram.fact_bounded|apply bounded_imp;[constructor|apply ArithmeticHereditaryFacts.fact_bounded]]]. Qed.
Lemma at_bounded P E : bounded (at_code P E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P E n l F f : rename_formula f (point P E n l F)=point (rename_parameters f P) (rename_term f E) (rename_term f n) (rename_term f l) (rename_term f F).
Proof. unfold point;cbn [rename_formula];rewrite scoped_rename,mapped_rename,head_rename,output_rename;reflexivity. Qed.
Lemma point_subst P E n l F f : subst_formula f (point P E n l F)=point (subst_parameters f P) (subst_term f E) (subst_term f n) (subst_term f l) (subst_term f F).
Proof. unfold point;cbn [subst_formula];rewrite scoped_subst,mapped_subst,head_subst,output_subst;reflexivity. Qed.
Lemma at_rename P E f : rename_formula f (at_code P E)=at_code (rename_parameters f P) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P E f : subst_formula f (at_code P E)=at_code (subst_parameters f P) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P E : inst E (property P)=at_code P E.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P E D (HP:derives G (before (property P) E)) (HD:derives G (Le (Succ D) E)) : derives G (at_code P D).
Proof. pose proof (use_row G _ E D HP HD) as A;rewrite property_inst in A;exact A. Defined.
Definition use_at G P E n l F (HP:derives G (at_code P E)) (HS:derives G (scoped P n l E)) (HF:derives G (mapped P E F))
 (HC:derives G (Le (head n l F) (raw_bound P))) : derives G (output P n l F).
Proof.
 pose (f:=fun z=>match z with 0=>F|1=>l|_=>n end).
 assert (HB:forall z,z<3->derives G (Le (f z) (raw_bound P))).
 { intros [|[|[|z]]] Hz;try lia;unfold f;apply reflects;
 [exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map) [E;F] 1 HF)|
 exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;l;E] 1 HS)|
 exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;l;E] 0 HS)]. }
 pose proof (assigned 3 G (raw_bound P) _ f HB HP) as A;rewrite point_subst,parameters_assign,!assign_up in A.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ A HS) HF) HC).
Defined.
End ArithmeticEnvironmentMapScopeSyntax.
