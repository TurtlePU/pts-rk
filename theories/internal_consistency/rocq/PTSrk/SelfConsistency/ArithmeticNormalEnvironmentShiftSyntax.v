(** Normal environment shifting: bounded induction on the original source
    list, with the ambient context fixed throughout the induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalCallBounds.
Module ArithmeticNormalEnvironmentShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalCallBounds.ArithmeticNormalCallBounds.
Definition bounds B V W L n:=And (Le (invoke Scope [Succ n;W]) B)
  (And (Le (both_head (Succ n) W) V) (Le (invoke Context [Succ n;W]) L)).
Lemma bounds_rename B V W L n f : rename_formula f (bounds B V W L n)=
  bounds (rename_term f B) (rename_term f V) (rename_term f W) (rename_term f L) (rename_term f n).
Proof. unfold bounds;cbn [rename_formula rename_term];rewrite !invoke_rename,both_rename;reflexivity. Qed.
Definition point W L A T n E F:=Imp (fact A (Succ L) Context [n;E])
  (Imp (fact T (Succ W) Natural [E;F]) (fact A (Succ L) Context [Succ n;F])).
Definition at_code W L A T n E:=BAll W
  (point (shift_term W) (shift_term L) (shift_term A) (shift_term T) (shift_term n) (shift_term E) (Var 0)).
Definition property W L A T n:=at_code (shift_term W) (shift_term L) (shift_term A) (shift_term T) (shift_term n) (Var 0).
Lemma point_bounded W L A T n E F : bounded (point W L A T n E F).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;apply fact_bounded]. Qed.
Lemma at_bounded W L A T n E : bounded (at_code W L A T n E).
Proof. apply bounded_all,point_bounded. Qed.
Lemma point_rename W L A T n E F f : rename_formula f (point W L A T n E F)=
  point (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f n) (rename_term f E) (rename_term f F).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst W L A T n E F s : subst_formula s (point W L A T n E F)=
  point (subst_term s W) (subst_term s L) (subst_term s A) (subst_term s T) (subst_term s n) (subst_term s E) (subst_term s F).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename W L A T n E f : rename_formula f (at_code W L A T n E)=
  at_code (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f n) (rename_term f E).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;reflexivity. Qed.
Lemma at_subst W L A T n E s : subst_formula s (at_code W L A T n E)=
  at_code (subst_term s W) (subst_term s L) (subst_term s A) (subst_term s T) (subst_term s n) (subst_term s E).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite point_subst,!lift_shift;reflexivity. Qed.
Lemma property_inst W L A T n E : inst E (property W L A T n)=at_code W L A T n E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W L A T n f : rename_formula (lift_rename f) (property W L A T n)=
  property (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f n).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W L A T n : past (property W L A T n)=
  before (property (shift_term W) (shift_term L) (shift_term A) (shift_term T) (shift_term n)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W L A T n E F (HU:derives G (at_code W L A T n E))
  (HS:derives G (fact A (Succ L) Context [n;E]))
  (HF:derives G (fact T (Succ W) Natural [E;F])) : derives G (fact A (Succ L) Context [Succ n;F]).
Proof.
  pose proof (all_elim G _ F HU) as H;cbn [inst subst_formula subst_term replace_zero] in H.
  rewrite point_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H.
  eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[exact H|]|exact HS]|exact HF].
  exact (reflects G _ _ (field_bound G T (Succ W) Natural [E;F] 1 HF)).
Defined.
Definition prior_value G W L A T n E a (HP:derives G (before (property W L A T n) E))
  (HA:derives G (Le (Succ a) E)) : derives G (at_code W L A T n a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticNormalEnvironmentShiftSyntax.
Print Assumptions ArithmeticNormalEnvironmentShiftSyntax.use_at.
Print Assumptions ArithmeticNormalEnvironmentShiftSyntax.prior_value.
