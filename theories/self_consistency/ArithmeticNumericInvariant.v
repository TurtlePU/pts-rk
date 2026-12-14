(** A bounded, concrete checker invariant for Positive/Natural calls: the
    decoded number is at most its auxiliary tree code. This is one coding
    component of internal soundness, not the Bottom-separation invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
  ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticScopedRenaming
  ArithmeticFormulaScopes ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticClauseFormula
  ArithmeticCallSyntax ArithmeticCallBounds.
Module ArithmeticNumericInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticScopedRenaming.ArithmeticScopedRenaming ArithmeticFormulaScopes.ArithmeticFormulaScopes
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCallBounds.ArithmeticCallBounds.
Definition numeric op t:=BAll t (BAll (shift_term t)
  (Imp (Eq (shift_term (shift_term t)) (invoke op [Var 1;Var 0])) (Le (Var 0) (Var 1)))).
Definition invariant:=And (numeric Positive (Var 0)) (numeric Natural (Var 0)).
Lemma numeric_bounded op t : bounded (numeric op t).
Proof. unfold numeric;repeat constructor. Qed.
Lemma invariant_bounded : bounded invariant.
Proof. apply bounded_and;apply numeric_bounded. Qed.
Lemma numeric_subst op t f : subst_formula f (numeric op t)=numeric op (subst_term f t).
Proof. unfold numeric,BAll;cbn [subst_formula subst_term];rewrite invoke_subst,!lift_shift;
  cbn [map subst_term lift_subst];reflexivity. Qed.
Lemma numeric_rename op t f : rename_formula f (numeric op t)=numeric op (rename_term f t).
Proof. unfold numeric,BAll;cbn [rename_formula rename_term];rewrite invoke_rename,!rename_shift;
  cbn [map rename_term lift_rename];reflexivity. Qed.
Lemma invariant_instance t : inst t invariant=And (numeric Positive t) (numeric Natural t).
Proof. unfold inst,invariant;cbn [subst_formula];rewrite !numeric_subst;reflexivity. Qed.
Lemma invariant_parameters f : rename_formula (lift_rename f) invariant=invariant.
Proof. unfold invariant;cbn [rename_formula];rewrite !numeric_rename;reflexivity. Qed.
Definition use_numeric G op x y (H:derives G (numeric op (invoke op [x;y]))) : derives G (Le y x).
Proof.
  pose proof (all_elim G _ x H) as H1.
  cbn [inst subst_formula subst_term replace_zero] in H1.
  repeat rewrite lift_shift in H1;repeat rewrite instantiate_shift_term in H1.
  pose proof (call_field G op [x;y] 0) as HX.
  pose proof (imp_elim _ _ _ H1 HX) as H2.
  pose proof (all_elim G _ y H2) as H3.
  cbn [inst subst_formula subst_term replace_zero] in H3.
  rewrite !invoke_subst in H3.
  repeat (progress (rewrite ?lift_shift,?instantiate_shift_term in H3;
    cbn [subst_term replace_zero lift_subst shift_term rename_term map] in H3)).
  pose proof (imp_elim _ _ _ H3 (call_field G op [x;y] 1)) as H4.
  exact (imp_elim _ _ _ H4 (eq_reflexivity G (invoke op [x;y]))).
Defined.
Definition positive_bound G x y (H:derives G (inst (invoke Positive [x;y]) invariant)) : derives G (Le y x).
Proof. rewrite invariant_instance in H;apply (use_numeric G Positive x y);eapply and_left;exact H. Defined.
Definition natural_bound G x y (H:derives G (inst (invoke Natural [x;y]) invariant)) : derives G (Le y x).
Proof. rewrite invariant_instance in H;apply (use_numeric G Natural x y);eapply and_right;exact H. Defined.
Definition numeric_intro G op x y (H:derives G (Le y x)) :
  derives G (numeric op (invoke op [x;y])).
Proof.
  pose proof (renaming _ _ S (renaming _ _ S H)) as HB.
  apply all_intro,imp_intro,all_intro,imp_intro,imp_intro.
  unfold shift_term;rewrite !invoke_rename;cbn [map rename_term].
  match goal with |-derives (?A::?C) _=>pose proof (here C A) as E end.
  eapply left_equality;[eapply second_argument;exact E|].
  eapply right_equality;[eapply first_argument;exact E|relax HB].
Defined.
Definition numeric_other G op oq xs (H:opcode_number oq<>opcode_number op) :
  derives G (numeric op (invoke oq xs)).
Proof.
  apply all_intro,imp_intro,all_intro,imp_intro,imp_intro,false_elim.
  unfold shift_term;rewrite !invoke_rename.
  match goal with |-derives (?A::?C) _=>pose proof (here C A) as E end.
  eapply different_calls;[exact H|exact E].
Defined.
Definition positive_intro G x y (H:derives G (Le y x)) :
  derives G (inst (invoke Positive [x;y]) invariant).
Proof. rewrite invariant_instance;apply and_intro;
  [apply numeric_intro;exact H|apply numeric_other;discriminate]. Defined.
Definition natural_intro G x y (H:derives G (Le y x)) :
  derives G (inst (invoke Natural [x;y]) invariant).
Proof. rewrite invariant_instance;apply and_intro;
  [apply numeric_other;discriminate|apply numeric_intro;exact H]. Defined.
Definition other_intro G op xs (HP:opcode_number op<>opcode_number Positive)
  (HN:opcode_number op<>opcode_number Natural) : derives G (inst (invoke op xs) invariant).
Proof. rewrite invariant_instance;apply and_intro;apply numeric_other;assumption. Defined.
End ArithmeticNumericInvariant.
Print Assumptions ArithmeticNumericInvariant.invariant_bounded.
Print Assumptions ArithmeticNumericInvariant.positive_bound.
Print Assumptions ArithmeticNumericInvariant.natural_bound.
