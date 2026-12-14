(** Actual one-step elimination for least finite models of the literal original
    Horn syntax. Concrete clause consequences are required as EA deductions. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFiniteSets ArithmeticFiniteComprehension
  ArithmeticPositiveClosureSyntax ArithmeticBoundedHornOperator ArithmeticFiniteFixedPoint
  ArithmeticHornConsequence ArithmeticMemberPredicate ArithmeticFiniteRelationInduction ArithmeticFiniteRelationConsequences.
Module ArithmeticFiniteHornInversion.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
  ArithmeticFiniteFixedPoint.ArithmeticFiniteFixedPoint ArithmeticHornConsequence.ArithmeticHornConsequence
  ArithmeticFiniteRelationInduction.ArithmeticFiniteRelationInduction
  ArithmeticFiniteRelationConsequences.ArithmeticFiniteRelationConsequences.
Definition relation_invariant G P I L V n
  (HL:derives G (least (operator P (shift_term V)) L n))
  (HC:derives G (program_consequence I (ArithmeticMemberPredicate.predicate L) P)) :
  derives G (invariant I L n).
Proof.
  pose proof (derive_consequence G P I (ArithmeticMemberPredicate.predicate L) V n HC) as Hstep.
  unfold consequence in Hstep;rewrite ArithmeticMemberPredicate.insert_predicate,ArithmeticMemberPredicate.interpretation in Hstep.
  pose proof (fresh_all G _ Hstep) as Dstep.
  pose proof (reverse G (operator P (shift_term V)) L n (operator_bounded P (shift_term V)) HL) as Himage.
  pose proof (fresh_all G _ Himage) as Dimage.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply imp_elim.
  - eapply imp_elim;[eapply imp_elim;[relax Dstep|apply under,under,here]|apply under,here].
  - eapply forward.
    + eapply imp_elim;[eapply imp_elim;[relax Dimage|apply under,under,here]|apply under,here].
    + apply here.
Defined.
Definition member_consequence G P I L V n x
  (HL:derives G (least (operator P (shift_term V)) L n))
  (HC:derives G (program_consequence I (ArithmeticMemberPredicate.predicate L) P))
  (HX:derives G (Le (Succ x) n)) (HM:derives G (member L x)) : derives G (inst x I).
Proof. eapply use_invariant;[eapply relation_invariant;[exact HL|exact HC]|exact HX|exact HM]. Defined.
End ArithmeticFiniteHornInversion.
Print Assumptions ArithmeticFiniteHornInversion.relation_invariant.
Print Assumptions ArithmeticFiniteHornInversion.member_consequence.
