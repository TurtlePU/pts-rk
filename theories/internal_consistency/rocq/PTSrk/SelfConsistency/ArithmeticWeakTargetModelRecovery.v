(** An accepted weak target recovers from arbitrary source models into
    models covering its actual raw endpoints and certificate. Beta rebuilds
    the original substitution using scoped inputs and uniqueness; function
    descent only exposes subterms. No source-carrier inclusion is required. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
Module ArithmeticWeakTargetModelRecovery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Definition weak V T n t d u:=ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [n;t;d;u].
Lemma weak_rename V T n t d u f : rename_formula f (weak V T n t d u)=weak
 (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold weak;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma weak_subst V T n t d u f : subst_formula f (weak V T n t d u)=weak
 (subst_term f V) (subst_term f T) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold weak,ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition bounds A D n t d u:=And (Le n A) (And (Le t A) (And (Le d D) (Le u A))).
Lemma bounds_rename A D n t d u f : rename_formula f (bounds A D n t d u)=bounds
 (rename_term f A) (rename_term f D) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. reflexivity. Qed.
Lemma bounds_subst A D n t d u f : subst_formula f (bounds A D n t d u)=bounds
 (subst_term f A) (subst_term f D) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. reflexivity. Qed.
Definition models B R V T W U Z Q A D:=(And (model B R (Succ B)) (And (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)) (And (model W U (Succ W)) (And (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)) (And (Le (ArithmeticScopeModelRecovery.capacity (ArithmeticScopeCarrier.scope_limit (Succ A))) W) (And (Le (ArithmeticSubstitutionModelRecovery.size A) W) (And (Le (ArithmeticShapeModelRecovery.limit D) Z) (Le (query WeakTarget [A;A;D;A]) Z)))))))).
Lemma models_rename B R V T W U Z Q A D f : rename_formula f (models B R V T W U Z Q A D)=models (rename_term f B) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f W) (rename_term f U) (rename_term f Z) (rename_term f Q) (rename_term f A) (rename_term f D).
Proof. unfold models;cbn [rename_formula];rewrite !model_rename,!ArithmeticNormalizedFacts.model_rename,
 ArithmeticScopeModelRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename,
 ArithmeticSubstitutionModelRecovery.size_rename,ArithmeticShapeModelRecovery.limit_rename;
 unfold query;rewrite invoke_rename;reflexivity. Qed.
Definition original G B R V T W U Z Q A D (HM:derives G (models B R V T W U Z Q A D)) : derives G (model B R (Succ B)).
Proof. exact (and_left _ _ _ HM). Defined.
Definition normalized G B R V T W U Z Q A D (HM:derives G (models B R V T W U Z Q A D)) : derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)).
Proof. apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition target_original G B R V T W U Z Q A D (HM:derives G (models B R V T W U Z Q A D)) : derives G (model W U (Succ W)).
Proof. apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition target_normalized G B R V T W U Z Q A D (HM:derives G (models B R V T W U Z Q A D)) : derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition scope_capacity G B R V T W U Z Q A D (HM:derives G (models B R V T W U Z Q A D)) : derives G (Le (ArithmeticScopeModelRecovery.capacity (ArithmeticScopeCarrier.scope_limit (Succ A))) W).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition substitution_capacity G B R V T W U Z Q A D (HM:derives G (models B R V T W U Z Q A D)) : derives G (Le (ArithmeticSubstitutionModelRecovery.size A) W).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition shape_capacity G B R V T W U Z Q A D (HM:derives G (models B R V T W U Z Q A D)) : derives G (Le (ArithmeticShapeModelRecovery.limit D) Z).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition query_capacity G B R V T W U Z Q A D (HM:derives G (models B R V T W U Z Q A D)) : derives G (Le (query WeakTarget [A;A;D;A]) Z).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact HM. Defined.
Definition raw_cover G B R V T W U Z Q A D (HM:derives G (models B R V T W U Z Q A D)) : derives G (Le A Z).
Proof. eapply transitive;[exact (call_field G (slot WeakTarget) [A;A;D;A] 0)|exact (query_capacity G B R V T W U Z Q A D HM)]. Defined.
Definition certificate_cover G B R V T W U Z Q A D (HM:derives G (models B R V T W U Z Q A D)) : derives G (Le D Z).
Proof. eapply transitive;[exact (call_field G (slot WeakTarget) [A;A;D;A] 2)|exact (query_capacity G B R V T W U Z Q A D HM)]. Defined.
Definition head_cover G B R V T W U Z Q A D n t d u (HM:derives G (models B R V T W U Z Q A D))
 (BN:derives G (Le n A)) (BT:derives G (Le t A)) (BD:derives G (Le d D)) (BU:derives G (Le u A)) : derives G (Le (query WeakTarget [n;t;d;u]) Z).
Proof.
 eapply transitive;[|exact (query_capacity G B R V T W U Z Q A D HM)].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact BN|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact BT|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact BD|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact BU|apply reflexive].
Defined.
Definition scoped G B R V T W U Z Q A D n t (HM:derives G (models B R V T W U Z Q A D))
 (HF:derives G (ArithmeticCheckerFacts.fact R (Succ B) Scope [n;t]))
 (HN:derives G (Le n (Succ A))) (HT:derives G (Le t A)) : derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]).
Proof.
 eapply ArithmeticScopeModelRecovery.from_fields;
 [exact (original G B R V T W U Z Q A D HM)|exact (target_original G B R V T W U Z Q A D HM)|exact (scope_capacity G B R V T W U Z Q A D HM)|exact HF|exact HN|apply successor_right;exact HT].
Defined.
Definition point V T Z Q A D d n t u:=Imp (weak V T n t d u) (Imp (bounds A D n t d u) (weak Z Q n t d u)).
Definition at_code V T Z Q A D d:=ArithmeticBoundedQuantifierBlocks.alls 3 V
 (point (up 3 V) (up 3 T) (up 3 Z) (up 3 Q) (up 3 A) (up 3 D) (up 3 d) (Var 2) (Var 1) (Var 0)).
Definition property V T Z Q A D:=at_code (shift_term V) (shift_term T) (shift_term Z) (shift_term Q) (shift_term A) (shift_term D) (Var 0).
Lemma at_bounded V T Z Q A D d : bounded (at_code V T Z Q A D d).
Proof. apply alls_bounded,bounded_imp;[apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_imp;[unfold bounds;repeat constructor|apply ArithmeticNormalizedFacts.fact_bounded]]. Qed.
Lemma point_rename V T Z Q A D d n t u f : rename_formula f (point V T Z Q A D d n t u)=point (rename_term f V) (rename_term f T) (rename_term f Z) (rename_term f Q) (rename_term f A) (rename_term f D) (rename_term f d) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite !weak_rename,bounds_rename;reflexivity. Qed.
Lemma at_rename V T Z Q A D d f : rename_formula f (at_code V T Z Q A D d)=at_code (rename_term f V) (rename_term f T) (rename_term f Z) (rename_term f Q) (rename_term f A) (rename_term f D) (rename_term f d).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma point_subst V T Z Q A D d n t u f : subst_formula f (point V T Z Q A D d n t u)=point (subst_term f V) (subst_term f T) (subst_term f Z) (subst_term f Q) (subst_term f A) (subst_term f D) (subst_term f d) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold point;cbn [subst_formula];rewrite !weak_subst,bounds_subst;reflexivity. Qed.
Lemma at_subst V T Z Q A D d f : subst_formula f (at_code V T Z Q A D d)=at_code (subst_term f V) (subst_term f T) (subst_term f Z) (subst_term f Q) (subst_term f A) (subst_term f D) (subst_term f d).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst V T Z Q A D d : inst d (property V T Z Q A D)=at_code V T Z Q A D d.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V T Z Q A D f : rename_formula (lift_rename f) (property V T Z Q A D)=property
 (rename_term f V) (rename_term f T) (rename_term f Z) (rename_term f Q) (rename_term f A) (rename_term f D).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V T Z Q A D : past (property V T Z Q A D)=before
 (property (shift_term V) (shift_term T) (shift_term Z) (shift_term Q) (shift_term A) (shift_term D)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V T Z Q A D d n t u (HP:derives G (at_code V T Z Q A D d))
 (HF:derives G (weak V T n t d u)) (HB:derives G (bounds A D n t d u)) : derives G (weak Z Q n t d u).
Proof.
 pose (f:=fun i=>match i with 0=>u|1=>t|_=>n end).
 assert (HV:forall i,i<3->derives G (Le (f i) V)).
 { intros [|[|[|i]]] Hi;try lia;unfold f;apply reflects;
 first [exact (field_bound G T (Succ V) (slot WeakTarget) [n;t;d;u] 3 HF)|exact (field_bound G T (Succ V) (slot WeakTarget) [n;t;d;u] 1 HF)|exact (field_bound G T (Succ V) (slot WeakTarget) [n;t;d;u] 0 HF)]. }
 pose proof (assigned 3 G V _ f HV HP) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HB).
Defined.
Definition prior G V T Z Q A D c d n t u (HP:derives G (before (property V T Z Q A D) c))
 (HD:derives G (Le (Succ d) c)) (HF:derives G (weak V T n t d u))
 (HB:derives G (bounds A D n t d u)) : derives G (weak Z Q n t d u).
Proof. pose proof (use_row G _ c d HP HD) as H;rewrite property_inst in H;exact (use_at G V T Z Q A D d n t u H HF HB). Defined.
Definition target_beta_branch G B R V T W U Z Q A D n t d u
 (HM:derives G (models B R V T W U Z Q A D)) (HP:derives G (before (property V T Z Q A D) d))
 (HB:derives G (bounds A D n t d u)) :
 branch target_beta G V R (Succ B) T (Succ V) (query WeakTarget [n;t;d;u]) (weak Z Q n t d u).
Proof.
 pose proof (push 7 V G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 7 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 V G _ HB) as PB;unfold raise in PB;rewrite bounds_rename in PB.
 unfold branch,raise;rewrite weak_rename.
 match goal with |-derives ?G _=>assert (PMlocal:derives G (models (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D))) by (relax PM) end.
 match goal with |-derives ?G _=>
 pose proof (argument G target_beta R (Succ B) T (Succ V) (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 0 eq_refl (here _ _)) as EN;
 change (derives G (Eq (Var 0) (up 7 n))) in EN;
 assert (BN:derives G (Le (Var 0) (up 7 A))) by
 (eapply left_equality;[apply symmetry;exact EN|eapply and_left;relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (argument G target_beta R (Succ B) T (Succ V) (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 1 eq_refl (here _ _)) as EI;
 change (derives G (Eq (binary TApp (binary TLam (Var 1) (Var 2)) (Var 3)) (up 7 t))) in EI;
 assert (BI:derives G (Le (binary TApp (binary TLam (Var 1) (Var 2)) (Var 3)) (up 7 A))) by
 (eapply left_equality;[apply symmetry;exact EI|eapply and_left;eapply and_right;relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (argument G target_beta R (Succ B) T (Succ V) (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 2 eq_refl (here _ _)) as ED;
 change (derives G (Eq (binary SContract (Var 4) (Var 5)) (up 7 d))) in ED;
 assert (BD:derives G (Le (binary SContract (Var 4) (Var 5)) (up 7 D))) by
 (eapply left_equality;[apply symmetry;exact ED|eapply and_left;do 2 eapply and_right;relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (argument G target_beta R (Succ B) T (Succ V) (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 3 eq_refl (here _ _)) as EO;
 change (derives G (Eq (Var 6) (up 7 u))) in EO;
 assert (BO:derives G (Le (Var 6) (up 7 A))) by
 (eapply left_equality;[apply symmetry;exact EO|do 3 eapply and_right;relax PB]) end.
 match goal with |-derives ?G _=>assert (R0:derives G (Le (Var 0) (up 7 A))) by (exact BN) end.
 match goal with |-derives ?G _=>assert (R1:derives G (Le (Var 1) (up 7 A))) by (eapply transitive;[apply forget_successor,first_bound|eapply transitive;[apply forget_successor,first_bound|exact BI]]) end.
 match goal with |-derives ?G _=>assert (R2:derives G (Le (Var 2) (up 7 A))) by (eapply transitive;[apply forget_successor,second_bound|eapply transitive;[apply forget_successor,first_bound|exact BI]]) end.
 match goal with |-derives ?G _=>assert (R3:derives G (Le (Var 3) (up 7 A))) by (eapply transitive;[apply forget_successor,second_bound|exact BI]) end.
 match goal with |-derives ?G _=>assert (R6:derives G (Le (Var 6) (up 7 A))) by (exact BO) end.
 match goal with |-derives ?G _=>assert (C4:derives G (Le (Var 4) (up 7 D))) by (eapply transitive;[apply forget_successor,first_bound|exact BD]) end.
 match goal with |-derives ?G _=>assert (C5:derives G (Le (Var 5) (up 7 D))) by (eapply transitive;[apply forget_successor,second_bound|exact BD]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G target_beta R (Succ B) T (Succ V) (query WeakTarget [n;t;d;u]) 0 (slot NShape) [Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as F0;
 assert (S0:derives G (shape (up 7 Z) (up 7 Q) ArithmeticReadbackShapeSyntax.Normal (Var 4))) by
 (eapply ArithmeticShapeModelRecovery.recover;
 [exact (normalized _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)|exact (target_normalized _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)|exact (shape_capacity _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)|exact F0|exact C4]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G target_beta R (Succ B) T (Succ V) (query WeakTarget [n;t;d;u]) 1 (slot NShape) [Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as F1;
 assert (S1:derives G (shape (up 7 Z) (up 7 Q) ArithmeticReadbackShapeSyntax.Normal (Var 5))) by
 (eapply ArithmeticShapeModelRecovery.recover;
 [exact (normalized _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)|exact (target_normalized _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)|exact (shape_capacity _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)|exact F1|exact C5]) end.
 match goal with |-derives ?G _=>pose proof (external_premise G target_beta R (Succ B) T (Succ V)
 (query WeakTarget [n;t;d;u]) 0 Scope [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as X0 end.
 match goal with |-derives ?G _=>pose proof (external_premise G target_beta R (Succ B) T (Succ V)
 (query WeakTarget [n;t;d;u]) 1 Scope [Succ (Var 0);Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as X1 end.
 match goal with |-derives ?G _=>pose proof (external_premise G target_beta R (Succ B) T (Succ V)
 (query WeakTarget [n;t;d;u]) 2 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as X2 end.
 match goal with |-derives ?G _=>pose proof (external_premise G target_beta R (Succ B) T (Succ V)
 (query WeakTarget [n;t;d;u]) 3 Substitute [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as X3 end.
 match goal with |-derives ?G _=>pose proof (external_premise G target_beta R (Succ B) T (Succ V)
 (query WeakTarget [n;t;d;u]) 4 Scope [Var 0;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as X4 end.
 match goal with |-derives ?G _=>assert (Y0:derives G (ArithmeticCheckerFacts.fact (up 7 U) (Succ (up 7 W)) Scope [Var 0;Var 1])) by
 (eapply scoped;[relax PM|exact X0|apply successor_right;exact R0|exact R1]) end.
 match goal with |-derives ?G _=>assert (Y1:derives G (ArithmeticCheckerFacts.fact (up 7 U) (Succ (up 7 W)) Scope [Succ (Var 0);Var 2])) by
 (eapply scoped;[relax PM|exact X1|apply successor_monotone;exact R0|exact R2]) end.
 match goal with |-derives ?G _=>assert (Y2:derives G (ArithmeticCheckerFacts.fact (up 7 U) (Succ (up 7 W)) Scope [Var 0;Var 3])) by
 (eapply scoped;[relax PM|exact X2|apply successor_right;exact R0|exact R3]) end.
 match goal with |-derives ?G _=>assert (Y4:derives G (ArithmeticCheckerFacts.fact (up 7 U) (Succ (up 7 W)) Scope [Var 0;Var 6])) by
 (eapply scoped;[relax PM|exact X4|apply successor_right;exact R0|exact R6]) end.
 match goal with |-derives ?G _=>assert (Y3:derives G (ArithmeticCheckerFacts.fact (up 7 U) (Succ (up 7 W)) Substitute [Zero;Var 3;Var 2;Var 6])) by
 (eapply ArithmeticSubstitutionModelRecovery.recover;
 [exact (original _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)|exact (target_original _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)|exact (substitution_capacity _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)|apply zero|exact X1|exact X2|exact X3|exact R0|exact R2|exact R3]) end.
 eapply (ArithmeticFactTransport.transport _ (up 7 Q) (Succ (up 7 Z)) (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6]);
 [repeat split;assumption|].
 eapply (ArithmeticNormalizedConstruction.instance _ target_beta 9 (up 7 Z) (up 7 U) (Succ (up 7 W)) (up 7 Q) (fun i=>Var i) WeakTarget [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6]);
 [reflexivity|exact (target_normalized _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)| |apply eq_reflexivity|apply eq_reflexivity| | |eapply head_cover;[relax PM|exact BN|exact BI|exact BD|exact BO]].
 - intros i Hi;change (i<7) in Hi;destruct i as [|[|[|[|[|[|[|i]]]]]]];try lia.
   + eapply transitive;[exact R0|exact (raw_cover _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)].
   + eapply transitive;[exact R1|exact (raw_cover _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)].
   + eapply transitive;[exact R2|exact (raw_cover _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)].
   + eapply transitive;[exact R3|exact (raw_cover _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)].
   + eapply transitive;[exact C4|exact (certificate_cover _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)].
   + eapply transitive;[exact C5|exact (certificate_cover _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)].
   + eapply transitive;[exact R6|exact (raw_cover _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q) (up 7 A) (up 7 D) PMlocal)].
 - match goal with |-derives ?G _=>change (derives G (And (inst (invoke (slot NShape) [Var 4]) (predicate (up 7 Q) (Succ (up 7 Z)))) (And (inst (invoke (slot NShape) [Var 5]) (predicate (up 7 Q) (Succ (up 7 Z)))) (Eq Zero Zero)))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|apply and_intro;[exact S1|apply eq_reflexivity]].
 - match goal with |-derives ?G _=>change (derives G (And (inst (invoke (Scope) [Var 0;Var 1]) (predicate (up 7 U) (Succ (up 7 W)))) (And (inst (invoke (Scope) [Succ (Var 0);Var 2]) (predicate (up 7 U) (Succ (up 7 W)))) (And (inst (invoke (Scope) [Var 0;Var 3]) (predicate (up 7 U) (Succ (up 7 W)))) (And (inst (invoke (Substitute) [Zero;Var 3;Var 2;Var 6]) (predicate (up 7 U) (Succ (up 7 W)))) (And (inst (invoke (Scope) [Var 0;Var 6]) (predicate (up 7 U) (Succ (up 7 W)))) (Eq Zero Zero))))))) end;rewrite !predicate_inst.
   apply and_intro;[exact Y0|].
   apply and_intro;[exact Y1|].
   apply and_intro;[exact Y2|].
   apply and_intro;[exact Y3|].
   apply and_intro;[exact Y4|].
   apply eq_reflexivity.
Defined.
Definition target_function_branch G B R V T W U Z Q A D n t d u
 (HM:derives G (models B R V T W U Z Q A D)) (HP:derives G (before (property V T Z Q A D) d))
 (HB:derives G (bounds A D n t d u)) :
 branch target_function G V R (Succ B) T (Succ V) (query WeakTarget [n;t;d;u]) (weak Z Q n t d u).
Proof.
 pose proof (push 5 V G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 5 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 5 V G _ HB) as PB;unfold raise in PB;rewrite bounds_rename in PB.
 unfold branch,raise;rewrite weak_rename.
 match goal with |-derives ?G _=>assert (PMlocal:derives G (models (up 5 B) (up 5 R) (up 5 V) (up 5 T) (up 5 W) (up 5 U) (up 5 Z) (up 5 Q) (up 5 A) (up 5 D))) by (relax PM) end.
 match goal with |-derives ?G _=>
 pose proof (argument G target_function R (Succ B) T (Succ V) (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 0 eq_refl (here _ _)) as EN;
 change (derives G (Eq (Var 0) (up 5 n))) in EN;
 assert (BN:derives G (Le (Var 0) (up 5 A))) by
 (eapply left_equality;[apply symmetry;exact EN|eapply and_left;relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (argument G target_function R (Succ B) T (Succ V) (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 1 eq_refl (here _ _)) as EI;
 change (derives G (Eq (binary TApp (Var 1) (Var 2)) (up 5 t))) in EI;
 assert (BI:derives G (Le (binary TApp (Var 1) (Var 2)) (up 5 A))) by
 (eapply left_equality;[apply symmetry;exact EI|eapply and_left;eapply and_right;relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (argument G target_function R (Succ B) T (Succ V) (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 2 eq_refl (here _ _)) as ED;
 change (derives G (Eq (unary SAppLeft (Var 3)) (up 5 d))) in ED;
 assert (BD:derives G (Le (unary SAppLeft (Var 3)) (up 5 D))) by
 (eapply left_equality;[apply symmetry;exact ED|eapply and_left;do 2 eapply and_right;relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (argument G target_function R (Succ B) T (Succ V) (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 3 eq_refl (here _ _)) as EO;
 change (derives G (Eq (binary TApp (Var 4) (Var 2)) (up 5 u))) in EO;
 assert (BO:derives G (Le (binary TApp (Var 4) (Var 2)) (up 5 A))) by
 (eapply left_equality;[apply symmetry;exact EO|do 3 eapply and_right;relax PB]) end.
 match goal with |-derives ?G _=>assert (R0:derives G (Le (Var 0) (up 5 A))) by (exact BN) end.
 match goal with |-derives ?G _=>assert (R1:derives G (Le (Var 1) (up 5 A))) by (eapply transitive;[apply forget_successor,first_bound|exact BI]) end.
 match goal with |-derives ?G _=>assert (R2:derives G (Le (Var 2) (up 5 A))) by (eapply transitive;[apply forget_successor,second_bound|exact BI]) end.
 match goal with |-derives ?G _=>assert (R4:derives G (Le (Var 4) (up 5 A))) by (eapply transitive;[apply forget_successor,first_bound|exact BO]) end.
 match goal with |-derives ?G _=>assert (C3:derives G (Le (Var 3) (up 5 D))) by (eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|exact BD]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G target_function R (Succ B) T (Succ V) (query WeakTarget [n;t;d;u]) 0 (slot WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as F0;
 pose proof (external_premise G target_function R (Succ B) T (Succ V) (query WeakTarget [n;t;d;u]) 0 Scope [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as X0;
 assert (S0:derives G (weak (up 5 Z) (up 5 Q) (Var 0) (Var 1) (Var 3) (Var 4))) by
 (eapply prior;[relax PP|eapply right_equality;[exact ED|apply ArithmeticPairDeductions.right_bound]|exact F0|apply and_intro;[exact R0|apply and_intro;[exact R1|apply and_intro;[exact C3|exact R4]]]]);
 assert (Y0:derives G (ArithmeticCheckerFacts.fact (up 5 U) (Succ (up 5 W)) Scope [Var 0;Var 2])) by
 (eapply scoped;[relax PM|exact X0|apply successor_right;exact R0|exact R2]) end.
 eapply (ArithmeticFactTransport.transport _ (up 5 Q) (Succ (up 5 Z)) (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)]);
 [repeat split;assumption|].
 eapply (ArithmeticNormalizedConstruction.instance _ target_function 10 (up 5 Z) (up 5 U) (Succ (up 5 W)) (up 5 Q) (fun i=>Var i) WeakTarget [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)]);
 [reflexivity|exact (target_normalized _ (up 5 B) (up 5 R) (up 5 V) (up 5 T) (up 5 W) (up 5 U) (up 5 Z) (up 5 Q) (up 5 A) (up 5 D) PMlocal)| |apply eq_reflexivity|apply eq_reflexivity| | |eapply head_cover;[relax PM|exact BN|exact BI|exact BD|exact BO]].
 - intros i Hi;change (i<5) in Hi;destruct i as [|[|[|[|[|i]]]]];try lia.
   + eapply transitive;[exact R0|exact (raw_cover _ (up 5 B) (up 5 R) (up 5 V) (up 5 T) (up 5 W) (up 5 U) (up 5 Z) (up 5 Q) (up 5 A) (up 5 D) PMlocal)].
   + eapply transitive;[exact R1|exact (raw_cover _ (up 5 B) (up 5 R) (up 5 V) (up 5 T) (up 5 W) (up 5 U) (up 5 Z) (up 5 Q) (up 5 A) (up 5 D) PMlocal)].
   + eapply transitive;[exact R2|exact (raw_cover _ (up 5 B) (up 5 R) (up 5 V) (up 5 T) (up 5 W) (up 5 U) (up 5 Z) (up 5 Q) (up 5 A) (up 5 D) PMlocal)].
   + eapply transitive;[exact C3|exact (certificate_cover _ (up 5 B) (up 5 R) (up 5 V) (up 5 T) (up 5 W) (up 5 U) (up 5 Z) (up 5 Q) (up 5 A) (up 5 D) PMlocal)].
   + eapply transitive;[exact R4|exact (raw_cover _ (up 5 B) (up 5 R) (up 5 V) (up 5 T) (up 5 W) (up 5 U) (up 5 Z) (up 5 Q) (up 5 A) (up 5 D) PMlocal)].
 - match goal with |-derives ?G _=>change (derives G (And (inst (invoke (slot WeakTarget) [Var 0;Var 1;Var 3;Var 4]) (predicate (up 5 Q) (Succ (up 5 Z)))) (Eq Zero Zero))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|apply eq_reflexivity].
 - match goal with |-derives ?G _=>change (derives G (And (inst (invoke (Scope) [Var 0;Var 2]) (predicate (up 5 U) (Succ (up 5 W)))) (Eq Zero Zero))) end;rewrite !predicate_inst.
   apply and_intro;[exact Y0|].
   apply eq_reflexivity.
Defined.
Definition point_step G B R V T W U Z Q A D n t d u (HM:derives G (models B R V T W U Z Q A D))
 (HP:derives G (before (property V T Z Q A D) d))
 (HF:derives G (weak V T n t d u)) (HB:derives G (bounds A D n t d u)) : derives G (weak Z Q n t d u).
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact (normalized G B R V T W U Z Q A D HM)|exact HF].
 split;[eapply target_beta_branch;eassumption|].
 split;[eapply target_function_branch;eassumption|exact tt].
Defined.
Definition at_step G B R V T W U Z Q A D d (HM:derives G (models B R V T W U Z Q A D))
 (HP:derives G (before (property V T Z Q A D) d)) : derives G (at_code V T Z Q A D d).
Proof.
 pose proof (push 3 V G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 3 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_recover G B R V T W U Z Q A D (HM:derives G (models B R V T W U Z Q A D)) : derives G (All (property V T Z Q A D)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?G _=>refine (eq_rect _ (fun A=>derives G A) _ _ (past_property V T Z Q A D)) end;apply here.
Defined.
Definition recover G B R V T W U Z Q A D n t d u (HM:derives G (models B R V T W U Z Q A D))
 (HF:derives G (weak V T n t d u)) (HB:derives G (bounds A D n t d u)) : derives G (weak Z Q n t d u).
Proof.
 pose proof (all_elim G _ d (all_recover G B R V T W U Z Q A D HM)) as HP;rewrite property_inst in HP.
 exact (use_at G V T Z Q A D d n t u HP HF HB).
Defined.
End ArithmeticWeakTargetModelRecovery.
Print Assumptions ArithmeticWeakTargetModelRecovery.all_recover.
Print Assumptions ArithmeticWeakTargetModelRecovery.recover.
