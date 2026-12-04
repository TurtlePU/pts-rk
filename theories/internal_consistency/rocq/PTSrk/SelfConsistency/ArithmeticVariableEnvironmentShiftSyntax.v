(** Consecutive-variable shifting: source-list induction with bounded variable offset. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalCallBounds.
Module ArithmeticVariableEnvironmentShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalCallBounds.ArithmeticNormalCallBounds.
Definition point W L A T i E F:=Imp (fact A (Succ L) Context [i;E])
  (Imp (fact T (Succ W) Natural [E;F]) (fact A (Succ L) Context [Succ i;F])).
Definition at_index W L A T i E:=BAll W
  (point (shift_term W) (shift_term L) (shift_term A) (shift_term T) (shift_term i) (shift_term E) (Var 0)).
Definition at_code B W L A T E:=BAll (Succ B)
  (at_index (shift_term W) (shift_term L) (shift_term A) (shift_term T) (Var 0) (shift_term E)).
Definition property B W L A T:=at_code (shift_term B) (shift_term W) (shift_term L) (shift_term A) (shift_term T) (Var 0).
Lemma point_bounded W L A T i E F : bounded (point W L A T i E F).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;apply fact_bounded]. Qed.
Lemma index_bounded W L A T i E : bounded (at_index W L A T i E).
Proof. apply bounded_all,point_bounded. Qed.
Lemma at_bounded B W L A T E : bounded (at_code B W L A T E).
Proof. apply bounded_all,index_bounded. Qed.
Lemma point_rename W L A T i E F f : rename_formula f (point W L A T i E F)=
  point (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f i) (rename_term f E) (rename_term f F).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst W L A T i E F s : subst_formula s (point W L A T i E F)=
  point (subst_term s W) (subst_term s L) (subst_term s A) (subst_term s T) (subst_term s i) (subst_term s E) (subst_term s F).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !fact_subst;reflexivity. Qed.
Lemma index_rename W L A T i E f : rename_formula f (at_index W L A T i E)=
  at_index (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f i) (rename_term f E).
Proof. unfold at_index,BAll;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;reflexivity. Qed.
Lemma index_subst W L A T i E s : subst_formula s (at_index W L A T i E)=
  at_index (subst_term s W) (subst_term s L) (subst_term s A) (subst_term s T) (subst_term s i) (subst_term s E).
Proof. unfold at_index,BAll;cbn [subst_formula subst_term];rewrite point_subst,!lift_shift;reflexivity. Qed.
Lemma at_rename B W L A T E f : rename_formula f (at_code B W L A T E)=
  at_code (rename_term f B) (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f E).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite index_rename,!rename_shift;reflexivity. Qed.
Lemma at_subst B W L A T E s : subst_formula s (at_code B W L A T E)=
  at_code (subst_term s B) (subst_term s W) (subst_term s L) (subst_term s A) (subst_term s T) (subst_term s E).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite index_subst,!lift_shift;reflexivity. Qed.
Lemma property_inst B W L A T E : inst E (property B W L A T)=at_code B W L A T E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B W L A T f : rename_formula (lift_rename f) (property B W L A T)=
  property (rename_term f B) (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B W L A T : past (property B W L A T)=
  before (property (shift_term B) (shift_term W) (shift_term L) (shift_term A) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B W L A T i E F (HU:derives G (at_code B W L A T E))
  (HI:derives G (Le i (Succ B))) (HS:derives G (fact A (Succ L) Context [i;E]))
  (HF:derives G (fact T (Succ W) Natural [E;F])) : derives G (fact A (Succ L) Context [Succ i;F]).
Proof.
  pose proof (all_elim G _ i HU) as H;cbn [inst subst_formula subst_term replace_zero] in H.
  rewrite index_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H.
  pose proof (all_elim G _ F (imp_elim _ _ _ H HI)) as D;cbn [inst subst_formula subst_term replace_zero] in D.
  rewrite point_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D.
  eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[exact D|]|exact HS]|exact HF].
  exact (reflects G _ _ (field_bound G T (Succ W) Natural [E;F] 1 HF)).
Defined.
Definition prior_value G B W L A T E a (HP:derives G (before (property B W L A T) E))
  (HA:derives G (Le (Succ a) E)) : derives G (at_code B W L A T a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticVariableEnvironmentShiftSyntax.
Print Assumptions ArithmeticVariableEnvironmentShiftSyntax.use_at.
Print Assumptions ArithmeticVariableEnvironmentShiftSyntax.prior_value.
