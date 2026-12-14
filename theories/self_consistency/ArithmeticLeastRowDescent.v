(** Expose a rule instance using a smaller least table. Removing a possible
    output label leaves enough premises to derive that label the first time.
    The other labels keep their original rules. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticFiniteComprehension ArithmeticFiniteSetActions
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax
  ArithmeticFiniteLeastRelation ArithmeticFiniteRelationConsequences ArithmeticFiniteFixedPoint ArithmeticHornClosureLaws
  ArithmeticFiniteRelationInduction ArithmeticMembershipInterpretation.
Module ArithmeticLeastRowDescent.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity.

Definition restrict (p : expression) A := Both (Guard A) p.
Definition fires p T n x := inst x (ArithmeticFiniteFixedPoint.image p T n).
Definition covers A B n x := before (Imp A (Or (Eq (Var 0) (shift_term x)) B)) n.

Definition invert G p A L n x (bp : bounded_expression p) (ba : bounded A)
  (model : derives G (least (restrict p A) L n))
  (bound : derives G (Le (Succ x) n)) (row : derives G (member L x)) :
  derives G (And (inst x A) (fires p L n x)).
Proof.
  pose proof (ArithmeticFiniteRelationConsequences.invert G (restrict p A) L n x
    (bounded_both _ _ (bounded_guard _ ba) bp) model bound row) as H.
  unfold fires,ArithmeticFiniteFixedPoint.image. rewrite ArithmeticHornClosureLaws.instance_formula. exact H.
Defined.

Definition closed_if_unfired G p A B T n x
  (cover : derives G (covers A B n x))
  (child : derives G (closed (restrict p B) T n))
  (absent : derives G (Not (fires p T n x))) : derives G (closed (restrict p A) T n).
Proof.
  pose proof (fresh_all _ _ cover) as HC.
  pose proof (fresh_all _ _ child) as HT.
  pose proof (renaming _ _ S absent) as denied.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  match goal with |- derives ?K _ =>
    pose proof (here _ _ : derives K (And A (ArithmeticFiniteFixedPoint.image p T n))) as step;
    assert (alternatives : derives K (Or (Eq (Var 0) (shift_term x)) B)) by
      (eapply imp_elim; [eapply imp_elim; [eapply imp_elim; [relax HC | apply under,under,here]
        | apply under,here] | exact (and_left _ _ _ step)]) end.
  eapply or_elim; [exact alternatives | |].
  - apply false_elim. eapply imp_elim; [relax denied |].
    match goal with |- derives ?K _ => change (derives K (shift_formula (inst x (ArithmeticFiniteFixedPoint.image p T n)))) end.
    rewrite <-instantiate_shift.
    eapply eq_subst; [apply here |].
    rewrite inst_insert,row_zero. apply under. exact (and_right _ _ _ step).
  - eapply imp_elim; [eapply imp_elim; [eapply imp_elim; [relax HT | apply under,under,under,here]
      | apply under,under,here] |].
    apply and_intro; [apply here | apply under; exact (and_right _ _ _ step)].
Defined.

Definition descend G p A B L T n x (bp : bounded_expression p) (bb : bounded B)
  (parent : derives G (least (restrict p A) L n))
  (row_bound : derives G (Le (Succ x) n)) (row : derives G (member L x))
  (cover : derives G (covers A B n x))
  (table_bound : derives G (Le T (capacity n))) (child : derives G (least (restrict p B) T n)) :
  derives G (fires p T n x).
Proof.
  eapply or_elim; [apply classical with (A := fires p T n x) | apply here |].
  apply false_elim. eapply imp_elim; [apply here |].
  assert (HC : derives (Not (fires p T n x) :: G) (closed (restrict p A) T n)).
  { eapply closed_if_unfired; [apply under; exact cover |
      apply under; exact (ArithmeticFiniteLeastRelation.least_closed _ _ _ _ child) | apply here]. }
  pose proof (ArithmeticFiniteLeastRelation.below_included _ _ L T n
    (under _ _ _ parent) (under _ _ _ table_bound) HC) as incl.
  exact (and_right _ _ _ (invert _ p B T n x bp bb (under _ _ _ child) (under _ _ _ row_bound)
    (use_included _ L T n x incl (under _ _ _ row_bound) (under _ _ _ row)))).
Defined.

(** Original membership follows even when the original table has irrelevant
    high bits. Its bounded membership formula is the induction predicate. *)
Definition included_original G p A T O n (child : derives G (least (restrict p A) T n))
  (original : derives G (closed p O n)) : derives G (included T O n).
Proof.
  change (derives G (ArithmeticFiniteRelationInduction.invariant (ArithmeticMembershipInterpretation.membership O) T n)).
  eapply ArithmeticFiniteRelationInduction.induction;
    [apply ArithmeticMembershipInterpretation.membership_bounded | exact child |].
  unfold ArithmeticFiniteRelationInduction.preservation.
  rewrite ArithmeticMembershipInterpretation.membership_insert,ArithmeticMembershipInterpretation.interpret_membership.
  pose proof (fresh_all _ _ original) as H. apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply imp_elim; [eapply imp_elim; [eapply imp_elim; [relax H | apply under,under,here]
    | apply under,here] | eapply and_right; apply here].
Defined.

Definition full_pool G p A O T n (original : derives G (least p O n)) (all_rows : derives G (before A n))
  (table_bound : derives G (Le T (capacity n))) (child : derives G (least (restrict p A) T n)) :
  derives G (included O T n).
Proof.
  eapply ArithmeticFiniteLeastRelation.below_included; [exact original | exact table_bound |].
  pose proof (fresh_all _ _ all_rows) as HA.
  pose proof (fresh_all _ _ (ArithmeticFiniteLeastRelation.least_closed _ _ _ _ child)) as HT.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply imp_elim; [eapply imp_elim; [eapply imp_elim; [relax HT | apply under,under,here] | apply under,here] |].
  apply and_intro; [eapply imp_elim; [eapply imp_elim; [relax HA|apply under,under,here]|apply under,here]|apply here].
Defined.
End ArithmeticLeastRowDescent.
Print Assumptions ArithmeticLeastRowDescent.descend.
Print Assumptions ArithmeticLeastRowDescent.included_original.
