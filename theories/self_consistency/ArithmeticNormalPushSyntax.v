(** Push normality for fixed ambient size and value, at every cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram.
Module ArithmeticNormalPushSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition point W L A T n u m E:=Imp (fact T (Succ W) (slot Push) [m;n;u;E]) (fact A (Succ L) Context [Add m n;E]).
Definition at_code W L A T n u m:=BAll W (point (shift_term W) (shift_term L) (shift_term A) (shift_term T) (shift_term n) (shift_term u) (shift_term m) (Var 0)).
Definition property W L A T n u:=at_code (shift_term W) (shift_term L) (shift_term A) (shift_term T) (shift_term n) (shift_term u) (Var 0).
Lemma point_bounded W L A T n u m E : bounded (point W L A T n u m E).
Proof. apply bounded_imp;apply fact_bounded. Qed.
Lemma at_bounded W L A T n u m : bounded (at_code W L A T n u m).
Proof. apply bounded_all,point_bounded. Qed.
Lemma point_rename W L A T n u m E f : rename_formula f (point W L A T n u m E)=
  point (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f n) (rename_term f u) (rename_term f m) (rename_term f E).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst W L A T n u m E s : subst_formula s (point W L A T n u m E)=
  point (subst_term s W) (subst_term s L) (subst_term s A) (subst_term s T) (subst_term s n) (subst_term s u) (subst_term s m) (subst_term s E).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename W L A T n u m f : rename_formula f (at_code W L A T n u m)=
  at_code (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f n) (rename_term f u) (rename_term f m).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;reflexivity. Qed.
Lemma at_subst W L A T n u m s : subst_formula s (at_code W L A T n u m)=
  at_code (subst_term s W) (subst_term s L) (subst_term s A) (subst_term s T) (subst_term s n) (subst_term s u) (subst_term s m).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite point_subst,!lift_shift;reflexivity. Qed.
Lemma property_inst W L A T n u m : inst m (property W L A T n u)=at_code W L A T n u m.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W L A T n u f : rename_formula (lift_rename f) (property W L A T n u)=
  property (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f n) (rename_term f u).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W L A T n u : past (property W L A T n u)=
  before (property (shift_term W) (shift_term L) (shift_term A) (shift_term T) (shift_term n) (shift_term u)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W L A T n u m E (HU:derives G (at_code W L A T n u m))
  (HF:derives G (fact T (Succ W) (slot Push) [m;n;u;E])) : derives G (fact A (Succ L) Context [Add m n;E]).
Proof.
  pose proof (all_elim G _ E HU) as H;cbn [inst subst_formula subst_term replace_zero] in H.
  rewrite point_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H.
  eapply imp_elim;[eapply imp_elim;[exact H|]|exact HF].
  exact (reflects G _ _ (field_bound G T (Succ W) (slot Push) [m;n;u;E] 3 HF)).
Defined.
Definition prior_value G W L A T n u m k (HP:derives G (before (property W L A T n u) m))
  (HK:derives G (Le (Succ k) m)) : derives G (at_code W L A T n u k).
Proof. pose proof (use_row G _ m k HP HK) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticNormalPushSyntax.
Print Assumptions ArithmeticNormalPushSyntax.use_at.
Print Assumptions ArithmeticNormalPushSyntax.prior_value.
