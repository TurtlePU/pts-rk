(** Inclusion between original least finite models when the local-witness
    and fact carriers increase. This is derived inside EA, by least induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDomainDeductions
  ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticFiniteComprehension ArithmeticPositiveSyntax
  ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticPositiveInterpretation
  ArithmeticFiniteRelationInduction ArithmeticBoundedHornOperator ArithmeticCheckerRules ArithmeticCheckerFacts
  ArithmeticPositiveCarrier ArithmeticHornCarrier ArithmeticMembershipInterpretation.
Module ArithmeticModelCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
  ArithmeticPositiveInterpretation.ArithmeticPositiveInterpretation ArithmeticFiniteRelationInduction.ArithmeticFiniteRelationInduction
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticMembershipInterpretation.ArithmeticMembershipInterpretation.
Definition preservation_law G P V W U (HL:derives G (Le V W))
  (HC:derives G (closed (operator P (shift_term W)) U (Succ W))) :
  derives G (preservation (operator P (shift_term V)) (membership U) (Succ V)).
Proof.
  pose proof (fresh_all G _ HC) as Hclosed.
  pose proof (renaming _ _ S HL) as Hcarrier.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _ =>
    assert (Hhead:derives C (Le (Succ (Var 0)) (Succ (shift_term W)))) by
      (eapply transitive;[apply under,here|apply successor_monotone;relax Hcarrier]);
    assert (Hinput:derives C (interpret (operator P (shift_term V))
      (ArithmeticInductionSyntax.insert (membership U)) (Succ (shift_term V)))) by apply here
  end.
  assert (E:interpret (operator P (shift_term V)) (ArithmeticInductionSyntax.insert (membership U))
    (Succ (shift_term V))=formula_of (operator P (shift_term V)) (shift_term U) (Succ (shift_term V)))
    by (rewrite membership_insert,interpret_membership;reflexivity).
  match type of Hinput with derives ?C _ =>
    pose proof (eq_rect _ (fun A=>derives C A) Hinput _ E) as Hformula end.
  eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[relax Hclosed|apply forget_successor;exact Hhead]|exact Hhead]|].
  eapply ArithmeticHornCarrier.program_monotone;[relax Hcarrier|].
  eapply ArithmeticPositiveCarrier.monotone;[apply successor_monotone;relax Hcarrier|exact Hformula].
Defined.
Definition included_models G P V W T U (HL:derives G (Le V W))
  (HS:derives G (least (operator P (shift_term V)) T (Succ V)))
  (HT:derives G (least (operator P (shift_term W)) U (Succ W))) : derives G (included T U (Succ V)).
Proof.
  exact (induction G (operator P (shift_term V)) (membership U) T (Succ V)
    (membership_bounded U) HS (preservation_law G P V W U HL (least_closed _ _ _ _ HT))).
Defined.
Definition original_included G V W T U (HL:derives G (Le V W))
  (HS:derives G (model V T (Succ V))) (HT:derives G (model W U (Succ W))) : derives G (included T U (Succ V)).
Proof. exact (included_models G ArithmeticCheckerRules.program V W T U HL HS HT). Defined.
Definition original_fact G V W T U op xs (HL:derives G (Le V W))
  (HS:derives G (model V T (Succ V))) (HT:derives G (model W U (Succ W)))
  (HF:derives G (fact T (Succ V) op xs)) : derives G (fact U (Succ W) op xs).
Proof.
  apply and_intro.
  - eapply transitive;[eapply and_left;exact HF|apply successor_monotone;exact HL].
  - eapply use_included;[exact (original_included G V W T U HL HS HT)|eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
End ArithmeticModelCarrier.
Print Assumptions ArithmeticModelCarrier.preservation_law.
Print Assumptions ArithmeticModelCarrier.included_models.
Print Assumptions ArithmeticModelCarrier.original_fact.
