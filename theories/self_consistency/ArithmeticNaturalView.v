(** Literal inversion property for Natural: the zero case, or an accepted
    Positive premise. No native decoder is used as an object-language fact. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
  ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence
  ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits.
Module ArithmeticNaturalView.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticBoundedDigits.ArithmeticBoundedDigits.
Definition view L t:=BAll t (BAll (shift_term t)
  (Imp (Eq (shift_term (shift_term t)) (invoke Natural [Var 1;Var 0]))
    (Or (And (Eq (Var 1) Zero) (Eq (Var 0) Zero))
      (member (shift_term (shift_term L)) (invoke Positive [Var 1;Var 0]))))).
Definition invariant L:=view (shift_term L) (Var 0).
Lemma view_bounded L t : bounded (view L t).
Proof. unfold view;apply bounded_all,bounded_all,bounded_imp;[constructor|].
  apply bounded_or;[apply bounded_and;constructor|apply digit_bounded]. Qed.
Lemma view_subst L t f : subst_formula f (view L t)=view (subst_term f L) (subst_term f t).
Proof. unfold view,BAll;cbn [subst_formula subst_term];rewrite member_subst,!invoke_subst,!lift_shift;
  cbn [map subst_term lift_subst];reflexivity. Qed.
Lemma view_rename L t f : rename_formula f (view L t)=view (rename_term f L) (rename_term f t).
Proof. unfold view,BAll;cbn [rename_formula rename_term];rewrite member_rename,!invoke_rename,!rename_shift;
  cbn [map rename_term lift_rename];reflexivity. Qed.
Lemma invariant_instance L t : inst t (invariant L)=view L t.
Proof. unfold invariant,inst;rewrite view_subst,instantiate_shift_term;reflexivity. Qed.
Lemma invariant_parameters L f : rename_formula (lift_rename f) (invariant L)=invariant (rename_term f L).
Proof. unfold invariant;rewrite view_rename,rename_shift;reflexivity. Qed.
Definition use_view G L x y (H:derives G (view L (invoke Natural [x;y]))) :
  derives G (Or (And (Eq x Zero) (Eq y Zero)) (member L (invoke Positive [x;y]))).
Proof.
  pose proof (all_elim G _ x H) as H1.
  cbn [inst subst_formula subst_term replace_zero] in H1.
  repeat rewrite lift_shift in H1;repeat rewrite instantiate_shift_term in H1.
  pose proof (imp_elim _ _ _ H1 (call_field G Natural [x;y] 0)) as H2.
  pose proof (all_elim G _ y H2) as H3.
  cbn [inst subst_formula subst_term replace_zero] in H3.
  rewrite !member_subst,!invoke_subst in H3.
  repeat (progress (rewrite ?lift_shift,?instantiate_shift_term in H3;
    cbn [subst_term replace_zero lift_subst shift_term rename_term map] in H3)).
  pose proof (imp_elim _ _ _ H3 (call_field G Natural [x;y] 1)) as H4.
  exact (imp_elim _ _ _ H4 (eq_reflexivity G (invoke Natural [x;y]))).
Defined.
Definition other G L op xs (H:opcode_number op<>opcode_number Natural) : derives G (view L (invoke op xs)).
Proof.
  apply all_intro,imp_intro,all_intro,imp_intro,imp_intro,false_elim.
  unfold shift_term;rewrite !invoke_rename.
  match goal with |-derives (?A::?C) _=>pose proof (here C A) as E end.
  eapply different_calls;[exact H|exact E].
Defined.
Definition zero_case G L : derives G (view L (invoke Natural [Zero;Zero])).
Proof.
  apply all_intro,imp_intro,all_intro,imp_intro,imp_intro,or_left,and_intro.
  all:match goal with |-derives (?A::?C) _=>pose proof (here C A) as E end.
  all:unfold shift_term in E;rewrite !invoke_rename in E;cbn [map rename_term] in E.
  - apply symmetry;eapply first_argument;exact E.
  - apply symmetry;eapply second_argument;exact E.
Defined.
Definition positive_case G L x y (H:derives G (member L (invoke Positive [x;y]))) :
  derives G (view L (invoke Natural [x;y])).
Proof.
  pose proof (renaming _ _ S (renaming _ _ S H)) as HP.
  rewrite !member_rename,!invoke_rename in HP;cbn [map] in HP.
  apply all_intro,imp_intro,all_intro,imp_intro,imp_intro,or_right.
  match goal with |-derives (?A::?C) _=>pose proof (here C A) as E end.
  unfold shift_term in E;rewrite !invoke_rename in E;cbn [map] in E.
  eapply member_equal.
  - apply call_two_equal;[eapply first_argument|eapply second_argument];exact E.
  - relax HP.
Defined.
End ArithmeticNaturalView.
Print Assumptions ArithmeticNaturalView.use_view.
Print Assumptions ArithmeticNaturalView.positive_case.
