(** A numerical capacity schedule for constructing scoped identities.
    Its rows contain only actual table digits and numerical growth bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticEnvironmentBuilderBounds ArithmeticIdentityModelSyntax ArithmeticIdentityCapacity.
Module ArithmeticIdentityIterationSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticEnvironmentBuilderBounds.ArithmeticEnvironmentBuilderBounds ArithmeticIdentityModelSyntax.ArithmeticIdentityModelSyntax ArithmeticIdentityCapacity.ArithmeticIdentityCapacity.
Definition previous T b i B j A:=And (Eq i (Succ j))
  (And (entry T b j A) (Le (limit A) B)).
Definition growth T b M i B:=Or (And (Eq i Zero) (Le (limit Zero) B))
  (exists_block 2 M (previous (up 2 T) (up 2 b) (up 2 i) (up 2 B) (Var 1) (Var 0))).
Definition row T b M i:=BAll M (Imp
  (entry (shift_term T) (shift_term b) (shift_term i) (Var 0))
  (growth (shift_term T) (shift_term b) (shift_term M) (shift_term i) (Var 0))).
Definition schedule T b M h:=BAll h (row (shift_term T) (shift_term b) (shift_term M) (Var 0)).
Definition at_code T b M i:=BAll M (Imp
  (entry (shift_term T) (shift_term b) (shift_term i) (Var 0)) (package (Var 0) (shift_term i))).
Definition point T b M h i:=Imp (Le i h) (at_code T b M i).
Definition property T b M h:=point (shift_term T) (shift_term b) (shift_term M) (shift_term h) (Var 0).
Lemma previous_bounded T b i B j A : bounded (previous T b i B j A).
Proof. apply bounded_and;[constructor|apply bounded_and;[apply entry_bounded|constructor]]. Qed.
Lemma growth_bounded T b M i B : bounded (growth T b M i B).
Proof. apply bounded_or;[repeat constructor|apply exists_bounded,previous_bounded]. Qed.
Lemma row_bounded T b M i : bounded (row T b M i).
Proof. apply bounded_all,bounded_imp;[apply entry_bounded|apply growth_bounded]. Qed.
Lemma schedule_bounded T b M h : bounded (schedule T b M h).
Proof. apply bounded_all,row_bounded. Qed.
Lemma at_bounded T b M i : bounded (at_code T b M i).
Proof. apply bounded_all,bounded_imp;[apply entry_bounded|apply package_bounded]. Qed.
Lemma point_bounded T b M h i : bounded (point T b M h i).
Proof. apply bounded_imp;[constructor|apply at_bounded]. Qed.
Lemma previous_rename T b i B j A f : rename_formula f (previous T b i B j A)=
  previous (rename_term f T) (rename_term f b) (rename_term f i) (rename_term f B) (rename_term f j) (rename_term f A).
Proof.
  unfold previous;cbn [rename_formula rename_term];rewrite entry_rename,limit_rename;reflexivity.
Qed.
Lemma previous_subst T b i B j A s : subst_formula s (previous T b i B j A)=
  previous (subst_term s T) (subst_term s b) (subst_term s i) (subst_term s B) (subst_term s j) (subst_term s A).
Proof.
  unfold previous;cbn [subst_formula subst_term];rewrite entry_subst,limit_subst;reflexivity.
Qed.
Lemma growth_rename T b M i B f : rename_formula f (growth T b M i B)=
  growth (rename_term f T) (rename_term f b) (rename_term f M) (rename_term f i) (rename_term f B).
Proof.
  unfold growth;cbn [rename_formula];rewrite block_rename,previous_rename;cbn [rename_term];rewrite !up_rename,limit_rename;
    cbn [rename_term lift_many lift_rename];reflexivity.
Qed.
Lemma growth_subst T b M i B s : subst_formula s (growth T b M i B)=
  growth (subst_term s T) (subst_term s b) (subst_term s M) (subst_term s i) (subst_term s B).
Proof.
  unfold growth;cbn [subst_formula];rewrite block_subst,previous_subst;cbn [subst_term];rewrite !lifted_up,limit_subst;
    cbn [subst_term lifts lift_subst];reflexivity.
Qed.
Lemma row_rename T b M i f : rename_formula f (row T b M i)=
  row (rename_term f T) (rename_term f b) (rename_term f M) (rename_term f i).
Proof.
  unfold row,BAll;cbn [rename_formula rename_term];rewrite entry_rename,growth_rename,!rename_shift;reflexivity.
Qed.
Lemma row_subst T b M i s : subst_formula s (row T b M i)=
  row (subst_term s T) (subst_term s b) (subst_term s M) (subst_term s i).
Proof.
  unfold row,BAll;cbn [subst_formula subst_term];rewrite entry_subst,growth_subst,!lift_shift;reflexivity.
Qed.
Lemma schedule_rename T b M h f : rename_formula f (schedule T b M h)=
  schedule (rename_term f T) (rename_term f b) (rename_term f M) (rename_term f h).
Proof.
  unfold schedule,BAll;cbn [rename_formula rename_term];rewrite row_rename,!rename_shift;reflexivity.
Qed.
Lemma schedule_subst T b M h s : subst_formula s (schedule T b M h)=
  schedule (subst_term s T) (subst_term s b) (subst_term s M) (subst_term s h).
Proof.
  unfold schedule,BAll;cbn [subst_formula subst_term];rewrite row_subst,!lift_shift;reflexivity.
Qed.
Lemma at_rename T b M i f : rename_formula f (at_code T b M i)=
  at_code (rename_term f T) (rename_term f b) (rename_term f M) (rename_term f i).
Proof.
  unfold at_code,BAll;cbn [rename_formula rename_term];rewrite entry_rename,package_rename,!rename_shift;reflexivity.
Qed.
Lemma at_subst T b M i s : subst_formula s (at_code T b M i)=
  at_code (subst_term s T) (subst_term s b) (subst_term s M) (subst_term s i).
Proof.
  unfold at_code,BAll;cbn [subst_formula subst_term];rewrite entry_subst,package_subst,!lift_shift;reflexivity.
Qed.
Lemma point_rename T b M h i f : rename_formula f (point T b M h i)=
  point (rename_term f T) (rename_term f b) (rename_term f M) (rename_term f h) (rename_term f i).
Proof.
  unfold point;cbn [rename_formula];rewrite at_rename;reflexivity.
Qed.
Lemma point_subst T b M h i s : subst_formula s (point T b M h i)=
  point (subst_term s T) (subst_term s b) (subst_term s M) (subst_term s h) (subst_term s i).
Proof.
  unfold point;cbn [subst_formula];rewrite at_subst;reflexivity.
Qed.
Lemma property_inst T b M h i : inst i (property T b M h)=point T b M h i.
Proof. unfold property,inst;rewrite point_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename T b M h f : rename_formula (lift_rename f) (property T b M h)=
  property (rename_term f T) (rename_term f b) (rename_term f M) (rename_term f h).
Proof. unfold property;rewrite point_rename,!rename_shift;reflexivity. Qed.
Lemma past_property T b M h : past (property T b M h)=
  before (property (shift_term T) (shift_term b) (shift_term M) (shift_term h)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_point G T b M h i B (HP:derives G (point T b M h i))
  (HI:derives G (Le i h)) (HB:derives G (Le B M)) (HD:derives G (entry T b i B)) : derives G (package B i).
Proof.
  pose proof (all_elim G _ B (imp_elim _ _ _ HP HI)) as D.
  cbn [inst subst_formula subst_term replace_zero] in D;rewrite entry_subst,package_subst in D;
    cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (imp_elim _ _ _ (imp_elim _ _ _ D HB) HD).
Defined.
Definition use_schedule G T b M h i B (HS:derives G (schedule T b M h))
  (HI:derives G (Le i h)) (HB:derives G (Le B M)) (HD:derives G (entry T b i B)) : derives G (growth T b M i B).
Proof.
  pose proof (all_elim G _ i HS) as D.
  cbn [inst subst_formula subst_term replace_zero] in D;rewrite row_subst,!instantiate_shift_term in D.
  pose proof (all_elim G _ B (imp_elim _ _ _ D HI)) as E.
  cbn [inst subst_formula subst_term replace_zero] in E;rewrite entry_subst,growth_subst in E;
    cbn [subst_term replace_zero] in E;rewrite !instantiate_shift_term in E.
  exact (imp_elim _ _ _ (imp_elim _ _ _ E HB) HD).
Defined.
Definition prior_value G T b M h i j (HP:derives G (before (property T b M h) i))
  (HJ:derives G (Le (Succ j) i)) : derives G (point T b M h j).
Proof. pose proof (use_row G _ i j HP HJ) as H;rewrite property_inst in H;exact H. Defined.
Definition index_equal G B i j (HE:derives G (Eq i j)) (HP:derives G (package B i)) : derives G (package B j).
Proof.
  pose proof (eq_subst G i j (package (shift_term B) (Var 0))) as D.
  unfold inst in D;rewrite !package_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D HE HP).
Defined.
End ArithmeticIdentityIterationSyntax.
Print Assumptions ArithmeticIdentityIterationSyntax.use_point.
Print Assumptions ArithmeticIdentityIterationSyntax.use_schedule.
