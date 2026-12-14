(** Literal bounded closure and least-relation certificates for positive
    operators. The operator's variable 0 is its proposed output label. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
  ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticFiniteChoiceSyntax ArithmeticFiniteComprehension
  ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticFiniteIntersection ArithmeticPrefixRules
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticBoundedDigits.
Module ArithmeticPositiveClosureSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFiniteChoiceSyntax.ArithmeticFiniteChoiceSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSets.ArithmeticFiniteSets
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteIntersection.ArithmeticFiniteIntersection
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions.
Definition closed p T n := before (Imp (formula_of p (shift_term T) (shift_term n))
  (member (shift_term T) (Var 0))) n.
Definition candidate p n := closed (insert p) (Var 0) (shift_term n).
Definition least p T n := realizes (meet (candidate p n) n) T n.
Lemma closed_subst p T n s : subst_formula s (closed p T n)=
  closed (substitute (lift_subst s) p) (subst_term s T) (subst_term s n).
Proof. unfold closed;rewrite before_subst;cbn [subst_formula];rewrite formula_subst,member_subst,!lift_shift;reflexivity. Qed.
Lemma closed_rename p T n f : rename_formula f (closed p T n)=
  closed (rename (lift_rename f) p) (rename_term f T) (rename_term f n).
Proof. unfold closed;rewrite before_rename;cbn [rename_formula];rewrite formula_rename,member_rename,!rename_shift;reflexivity. Qed.
Lemma candidate_inst p n T : inst T (candidate p n)=closed p T n.
Proof. unfold inst,candidate;rewrite closed_subst,insert_inst;cbn [subst_term replace_zero];rewrite instantiate_shift_term;reflexivity. Qed.
Lemma candidate_rename p n f : rename_formula (lift_rename f) (candidate p n)=
  candidate (rename (lift_rename f) p) (rename_term f n).
Proof. unfold candidate;rewrite closed_rename,insert_rename,rename_shift;reflexivity. Qed.
Lemma candidate_insert p n : ArithmeticInductionSyntax.insert (candidate p n)=candidate (insert p) (shift_term n).
Proof. exact (candidate_rename p n S). Qed.
Lemma least_rename p T n f : rename_formula f (least p T n)=
  least (rename (lift_rename f) p) (rename_term f T) (rename_term f n).
Proof. unfold least;rewrite realizes_rename,meet_rename,candidate_rename;reflexivity. Qed.
Lemma closed_bounded p T n : bounded_expression p->bounded (closed p T n).
Proof. intro H;unfold closed,before;apply bounded_all,bounded_imp;[constructor|apply bounded_imp;
  [apply formula_bounded,H|apply ArithmeticBoundedDigits.digit_bounded]]. Qed.
Lemma candidate_bounded p n : bounded_expression p->bounded (candidate p n).
Proof. intro H;apply closed_bounded,rename_bounded_expression,H. Qed.
Definition use_closed G p T n i (H:derives G (closed p T n)) (HI:derives G (Le (Succ i) n)) :
  derives G (Imp (formula_of (substitute (replace_zero i) p) T n) (member T i)).
Proof.
  pose proof (ArithmeticPrefixRules.use_row G _ n i H HI) as D.
  cbn [inst subst_formula] in D;rewrite formula_subst,member_subst in D.
  cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact D.
Defined.
End ArithmeticPositiveClosureSyntax.
Print Assumptions ArithmeticPositiveClosureSyntax.candidate_bounded.
Print Assumptions ArithmeticPositiveClosureSyntax.use_closed.
