(** Bounded Positive existence, with the recursive premise discharged by
    actual EA course-of-values induction on the represented VALUE. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
  ArithmeticCallBounds ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticCheckerFacts ArithmeticPositiveCases ArithmeticHalvingDeductions ArithmeticHalvingDescent
  ArithmeticNumericEnvelopes ArithmeticPositiveTotalitySyntax ArithmeticPositiveCertificates.
Module ArithmeticPositiveTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticPositiveCases.ArithmeticPositiveCases ArithmeticHalvingDeductions.ArithmeticHalvingDeductions
  ArithmeticHalvingDescent.ArithmeticHalvingDescent ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes
  ArithmeticPositiveTotalitySyntax.ArithmeticPositiveTotalitySyntax ArithmeticPositiveCertificates.ArithmeticPositiveCertificates.
Definition digit_step G odd W T n q (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T) n)) (HN:derives G (Le (Succ (Succ Zero)) n))
  (HW:derives G (Le (head_limit n) W)) (E:derives G (Eq n (value odd q))) : derives G (certificate W T n).
Proof.
  pose proof (child_positive G odd n q HN E) as HQ.
  pose proof (child_descent G odd n q HN E) as HS.
  assert (HC:derives G (certificate W T q)).
  { eapply use_total;[eapply prior_value;[exact HP|exact HS]|exact HQ|].
    eapply transitive;[apply head_monotone,forget_successor;exact HS|exact HW]. }
  eapply certificate_equal;[apply symmetry;exact E|].
  eapply ArithmeticPositiveCertificates.digit;[exact HL|exact HC|].
  eapply transitive;[apply head_monotone|exact HW].
  eapply left_equality;[exact E|apply reflexive].
Defined.
Definition large_step G W T n (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T) n)) (HN:derives G (Le (Succ (Succ Zero)) n))
  (HW:derives G (Le (head_limit n) W)) : derives G (certificate W T n).
Proof.
  pose proof (renaming _ _ S HL) as HM;rewrite model_rename in HM;cbn [rename_term] in HM.
  pose proof (renaming _ _ S HP) as Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (renaming _ _ S HN) as Hlarge;cbn [rename_formula rename_term] in Hlarge.
  pose proof (renaming _ _ S HW) as Hcapacity;cbn [rename_formula] in Hcapacity;rewrite head_limit_rename in Hcapacity.
  eapply ex_elim;[apply quotient_total|].
  unfold shift_formula;rewrite certificate_rename.
  eapply or_elim;[eapply and_right;apply here| |].
  - eapply (digit_step _ false);[relax HM|relax Hprior|relax Hlarge|relax Hcapacity|apply here].
  - eapply (digit_step _ true);[relax HM|relax Hprior|relax Hlarge|relax Hcapacity|apply here].
Defined.
Definition point_step G W T n (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T) n)) (HN:derives G (Le (Succ Zero) n))
  (HW:derives G (Le (head_limit n) W)) : derives G (certificate W T n).
Proof.
  eapply or_elim;[apply discrete;exact HN| |].
  - eapply certificate_equal;[apply here|apply ArithmeticPositiveCertificates.one;[apply under;exact HL|]].
    eapply transitive;[apply head_monotone,under;exact HN|apply under;exact HW].
  - eapply large_step;[apply under;exact HL|apply under;exact HP|apply here|apply under;exact HW].
Defined.
Definition total_step G W T n (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T) n)) : derives G (total W T n).
Proof. apply imp_intro,imp_intro;eapply point_step;[relax HL|relax HP|apply under,here|apply here]. Defined.
Definition all_positive G W T (HL:derives G (model W T (Succ W))) : derives G (All (property W T)).
Proof.
  apply course_of_values;[apply total_bounded|].
  pose proof (renaming _ _ S HL) as HM;rewrite model_rename in HM;cbn [rename_term] in HM.
  apply all_intro,imp_intro;apply total_step;[apply under;exact HM|].
  match goal with |-derives ?C _ =>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end.
  apply here.
Defined.
Definition positive_total G W T n (HL:derives G (model W T (Succ W)))
  (HN:derives G (Le (Succ Zero) n)) (HW:derives G (Le (head_limit n) W)) : derives G (certificate W T n).
Proof. pose proof (all_elim G _ n (all_positive G W T HL)) as H;rewrite property_inst in H;
  exact (use_total G W T n H HN HW). Defined.
End ArithmeticPositiveTotality.
Print Assumptions ArithmeticPositiveTotality.all_positive.
Print Assumptions ArithmeticPositiveTotality.positive_total.
