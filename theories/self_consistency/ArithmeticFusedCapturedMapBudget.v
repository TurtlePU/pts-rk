(** One insertion at any cutoff costs one squaring of the complete
    environment code. The entry proof uses the raw shift polynomial
    at the actual cutoff stored in the map row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticPairSquaring ArithmeticStrongInduction ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticEnvironmentMapProgram ArithmeticShiftPolynomial ArithmeticFusedClosureBudget
 ArithmeticHereditaryProgram ArithmeticClauseAssignments ArithmeticDomainDeductions ArithmeticQuantifierBlocks.
Module ArithmeticFusedCapturedMapBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticPairSquaring.ArithmeticPairSquaring.
Import ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Module M:=ArithmeticEnvironmentMapProgram.ArithmeticEnvironmentMapProgram.
Definition point W T E c F:=Imp (M.fact T (Succ W) c E F) (Le F (square E)).
Definition at_code W T E:=alls 2 W (point (up 2 W) (up 2 T) (up 2 E) (Var 1) (Var 0)).
Definition property W T:=at_code (shift_term W) (shift_term T) (Var 0).
Lemma point_bounded W T E c F : bounded (point W T E c F).
Proof. apply bounded_imp;[apply M.fact_bounded|constructor]. Qed.
Lemma point_rename W T E c F f : rename_formula f (point W T E c F)=
 point (rename_term f W) (rename_term f T) (rename_term f E) (rename_term f c) (rename_term f F).
Proof. unfold point,square;cbn [rename_formula rename_term];rewrite M.fact_rename;reflexivity. Qed.
Lemma point_subst W T E c F f : subst_formula f (point W T E c F)=
 point (subst_term f W) (subst_term f T) (subst_term f E) (subst_term f c) (subst_term f F).
Proof. unfold point,square;cbn [subst_formula subst_term];rewrite M.fact_subst;reflexivity. Qed.
Lemma at_bounded W T E : bounded (at_code W T E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename W T E f : rename_formula f (at_code W T E)=at_code (rename_term f W) (rename_term f T) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma at_subst W T E f : subst_formula f (at_code W T E)=at_code (subst_term f W) (subst_term f T) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst W T E : inst E (property W T)=at_code W T E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T f : rename_formula (lift_rename f) (property W T)=property (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T : past (property W T)=before (property (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T E c F (HP:derives G (at_code W T E))
 (HF:derives G (M.fact T (Succ W) c E F)) : derives G (Le F (square E)).
Proof.
 pose (s:=fun i : nat=>match i with 0=>F|_=>c end).
 assert (HB:forall z,z<2->derives G (Le (s z) W)).
 { intros [|[|z]] Hz;try lia;unfold s;apply reflects;
   [exact (field_bound G T (Succ W) Context [c;E;F] 2 HF)|exact (field_bound G T (Succ W) Context [c;E;F] 0 HF)]. }
 pose proof (assigned 2 G W _ s HB HP) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ H HF).
Defined.
Definition prior_value G W T E a (HP:derives G (before (property W T) E))
 (HA:derives G (Le (Succ a) E)) : derives G (at_code W T a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.

Definition empty_step G B W R T k E F :
 branch M.empty_rule G W R (Succ B) T (Succ W) (M.query k E F) (Le F (ArithmeticPairSquaring.square E)).
Proof.
 unfold branch,raise;cbn [rename_formula];rewrite ArithmeticPairSquaring.square_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C M.empty_rule R (Succ B) T (Succ W) Context
    [Var 0;atom GEmpty;atom GEmpty] [k;E;F] 1 eq_refl (here _ _)) as HE;
  pose proof (argument C M.empty_rule R (Succ B) T (Succ W) Context
    [Var 0;atom GEmpty;atom GEmpty] [k;E;F] 2 eq_refl (here _ _)) as HF end.
 eapply right_equality;[apply multiplication;exact HE|].
 eapply left_equality;[exact HF|apply ArithmeticPairSquaring.lower].
Defined.
Definition extension_step G B W R T k E F
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HP:derives G (before (property W T) E)) :
 branch M.extension_rule G W R (Succ B) T (Succ W) (M.query k E F) (Le F (ArithmeticPairSquaring.square E)).
Proof.
 pose proof (push 5 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 5 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch,raise;cbn [rename_formula];rewrite ArithmeticPairSquaring.square_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C M.extension_rule R (Succ B) T (Succ W) Context
    [Var 0;ArithmeticCheckerProgram.binary GExtend (Var 1) (Var 3);ArithmeticCheckerProgram.binary GExtend (Var 2) (Var 4)] [k;E;F] 1 eq_refl (here _ _)) as HE;
  pose proof (argument C M.extension_rule R (Succ B) T (Succ W) Context
    [Var 0;ArithmeticCheckerProgram.binary GExtend (Var 1) (Var 3);ArithmeticCheckerProgram.binary GExtend (Var 2) (Var 4)] [k;E;F] 2 eq_refl (here _ _)) as HF;
  pose proof (recursive_premise C M.extension_rule R (Succ B) T (Succ W) (M.query k E F)
    0 Context [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
  pose proof (external_premise C M.extension_rule R (Succ B) T (Succ W) (M.query k E F)
    0 Shift [Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
  assert (IH:derives C (at_code (up 5 W) (up 5 T) (Var 1)))
    by (eapply prior_value;[relax PP|eapply right_equality;[exact HE|apply first_bound]]);
  pose proof (use_at C (up 5 W) (up 5 T) (Var 1) (Var 0) (Var 2) IH HC) as Hparent end.
 eapply right_equality;[apply multiplication;exact HE|].
 eapply left_equality;[exact HF|].
 eapply ArithmeticPairSquaring.binary_bound;[exact Hparent|].
 eapply ArithmeticShiftPolynomial.bound;[relax PR|exact HS].
Defined.
Definition point_step G B W R T k E F
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (M.model W R (Succ B) T (Succ W)))
 (HP:derives G (before (property W T) E))
 (HF:derives G (M.fact T (Succ W) k E F)) : derives G (Le F (ArithmeticPairSquaring.square E)).
Proof. eapply M.cases;[|exact HM|exact HF];split;[apply empty_step|split;[apply extension_step;assumption|exact tt]]. Defined.
Definition at_step G B W R T E
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (M.model W R (Succ B) T (Succ W)))
 (HP:derives G (before (property W T) E)) : derives G (at_code W T E).
Proof.
 pose proof (push 2 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite M.model_rename in PM.
 pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PR|relax PM|relax PP|apply here].
Defined.
Definition all_bounds G B W R T
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (M.model W R (Succ B) T (Succ W))) : derives G (All (property W T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite M.model_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PR|relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end;apply here.
Defined.
Definition bound G B W R T k E F
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (M.model W R (Succ B) T (Succ W)))
 (HF:derives G (M.fact T (Succ W) k E F)) : derives G (Le F (ArithmeticPairSquaring.square E)).
Proof.
 pose proof (all_elim G _ E (all_bounds G B W R T MR HM)) as HP;rewrite property_inst in HP.
 exact (use_at G W T E k F HP HF).
Defined.
Definition stored G B W R T c E F V q (mr:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (mt:derives G (M.model W R (Succ B) T (Succ W))) (map0:derives G (M.fact T (Succ W) c E F))
 (old:derives G (ArithmeticFusedClosureBudget.stored V q E)):derives G (ArithmeticFusedClosureBudget.stored V (Succ q) F).
Proof. eapply ArithmeticFusedClosureBudget.square;[exact (bound G B W R T c E F mr mt map0)|exact old]. Defined.
End ArithmeticFusedCapturedMapBudget.
Print Assumptions ArithmeticFusedCapturedMapBudget.bound.
Print Assumptions ArithmeticFusedCapturedMapBudget.stored.
