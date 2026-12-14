(** Least positive relations exist inside EA on every finite carrier. Closure
    is derived from syntactic monotonicity, not added as a certificate premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
  ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteIntersection
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax.
Module ArithmeticFiniteLeastRelation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteIntersection.ArithmeticFiniteIntersection
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions
  ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax.
Definition construct_least G p n (HP:bounded_expression p) :
  derives G (BEx (capacity n) (least (insert p) (Var 0) (shift_term n))).
Proof.
  pose proof (ArithmeticFiniteIntersection.construct G (candidate p n) n (candidate_bounded p n HP)) as D.
  rewrite candidate_insert in D;exact D.
Defined.
Definition below_included G p L T n (HL:derives G (least p L n))
  (HT:derives G (Le T (capacity n))) (HC:derives G (closed p T n)) :
  derives G (included L T n).
Proof.
  pose proof (renaming _ _ S HL) as HL0;rewrite least_rename in HL0.
  pose proof (renaming _ _ S HT) as HT0.
  pose proof (renaming _ _ S HC) as HC0;rewrite closed_rename in HC0.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply ArithmeticFiniteIntersection.below with (C:=candidate (insert p) (shift_term n)).
  - relax HL0.
  - apply under,here.
  - relax HT0.
  - rewrite candidate_inst;relax HC0.
  - apply here.
Defined.
Definition least_closed G p L n (HL:derives G (least p L n)) : derives G (closed p L n).
Proof.
  pose proof (renaming _ _ S HL) as HL0;rewrite least_rename in HL0.
  pose proof (renaming _ _ S HL0) as HL1;rewrite least_rename in HL1.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _=>
    assert (HI:derives C (Le (Succ (Var 0)) (shift_term n))) by (apply under,here);
    assert (HO:derives C (formula_of p (shift_term L) (shift_term n))) by apply here end.
  eapply ArithmeticFiniteIntersection.above with (C:=candidate (insert p) (shift_term n)).
  - relax HL0.
  - exact HI.
  - pose proof (renaming _ _ S HI) as HI1.
    pose proof (renaming _ _ S HO) as HO1;rewrite formula_rename in HO1.
    apply all_intro,imp_intro,imp_intro.
    match goal with |-derives ?C _=>
      assert (HC:derives C (closed (insert (insert p)) (Var 0) (shift_term (shift_term n)))) by apply here;
      assert (HJ:derives C (Le (Succ (Var 1)) (shift_term (shift_term n)))) by (relax HI1);
      pose proof (use_closed C (insert (insert p)) (Var 0) (shift_term (shift_term n)) (Var 1) HC HJ) as D end.
    rewrite two_insert_inst in D;apply (imp_elim _ _ _ D).
    eapply monotone.
    + eapply below_included;[relax HL1|apply under,here|exact HC].
    + relax HO1.
Defined.
Definition exists_least_closed G p n (HP:bounded_expression p) : derives G
  (BEx (capacity n) (And (least (insert p) (Var 0) (shift_term n))
    (closed (insert p) (Var 0) (shift_term n)))).
Proof.
  eapply ex_elim;[apply construct_least;exact HP|].
  apply fresh_exists,and_intro;[eapply and_left;apply here|].
  apply and_intro;[eapply and_right;apply here|apply least_closed;eapply and_right;apply here].
Defined.
End ArithmeticFiniteLeastRelation.
Print Assumptions ArithmeticFiniteLeastRelation.below_included.
Print Assumptions ArithmeticFiniteLeastRelation.least_closed.
Print Assumptions ArithmeticFiniteLeastRelation.exists_least_closed.
