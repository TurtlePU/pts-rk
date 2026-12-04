(** Consecutive variables in actual identities with every output quantified below its source carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticVariableIdentitySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition point W L A T n E:=Imp (fact T (Succ W) Scope [n;E]) (fact A (Succ L) Context [Zero;E]).
Definition at_code W L A T n:=BAll W
  (point (shift_term W) (shift_term L) (shift_term A) (shift_term T) (shift_term n) (Var 0)).
Definition property W L A T:=at_code (shift_term W) (shift_term L) (shift_term A) (shift_term T) (Var 0).
Lemma point_bounded W L A T n E : bounded (point W L A T n E).
Proof. apply bounded_imp;apply fact_bounded. Qed.
Lemma at_bounded W L A T n : bounded (at_code W L A T n).
Proof. apply bounded_all,point_bounded. Qed.
Lemma point_rename W L A T n E f : rename_formula f (point W L A T n E)=
  point (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f n) (rename_term f E).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst W L A T n E s : subst_formula s (point W L A T n E)=
  point (subst_term s W) (subst_term s L) (subst_term s A) (subst_term s T) (subst_term s n) (subst_term s E).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename W L A T n f : rename_formula f (at_code W L A T n)=
  at_code (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f n).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;reflexivity. Qed.
Lemma at_subst W L A T n s : subst_formula s (at_code W L A T n)=
  at_code (subst_term s W) (subst_term s L) (subst_term s A) (subst_term s T) (subst_term s n).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite point_subst,!lift_shift;reflexivity. Qed.
Lemma property_inst W L A T n : inst n (property W L A T)=at_code W L A T n.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W L A T f : rename_formula (lift_rename f) (property W L A T)=
  property (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W L A T : past (property W L A T)=
  before (property (shift_term W) (shift_term L) (shift_term A) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W L A T n E (HU:derives G (at_code W L A T n))
  (HF:derives G (fact T (Succ W) Scope [n;E])) : derives G (fact A (Succ L) Context [Zero;E]).
Proof.
  pose proof (all_elim G _ E HU) as H;cbn [inst subst_formula subst_term replace_zero] in H.
  rewrite point_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H.
  eapply imp_elim;[eapply imp_elim;[exact H|]|exact HF].
  exact (reflects G _ _ (field_bound G T (Succ W) Scope [n;E] 1 HF)).
Defined.
Definition prior_value G W L A T n k (HP:derives G (before (property W L A T) n))
  (HK:derives G (Le (Succ k) n)) : derives G (at_code W L A T k).
Proof. pose proof (use_row G _ n k HP HK) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticVariableIdentitySyntax.
Print Assumptions ArithmeticVariableIdentitySyntax.use_at.
Print Assumptions ArithmeticVariableIdentitySyntax.prior_value.
