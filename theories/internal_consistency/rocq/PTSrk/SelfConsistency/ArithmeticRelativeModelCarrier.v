(** Inclusion of relative least finite models is an EA deduction. Local,
    recursive and external carriers are enlarged together, retaining guards. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDomainDeductions
  ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticFiniteComprehension ArithmeticPositiveSyntax
  ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticPositiveInterpretation
  ArithmeticFiniteRelationInduction ArithmeticPositiveCarrier ArithmeticMembershipInterpretation
  ArithmeticRelativeHornSyntax ArithmeticRelativeCarrier ArithmeticModelCarrier ArithmeticCheckerFacts
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
Module ArithmeticRelativeModelCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
  ArithmeticPositiveInterpretation.ArithmeticPositiveInterpretation ArithmeticFiniteRelationInduction.ArithmeticFiniteRelationInduction
  ArithmeticMembershipInterpretation.ArithmeticMembershipInterpretation
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.
Definition preservation_law G P V W R m S p U (HV:derives G (Le V W))
  (HB:derives G (Le m p)) (HI:derives G (included R S m))
  (HC:derives G (closed (operator P (shift_term W) (shift_term S) (shift_term p)) U (Succ W))) :
  derives G (preservation (operator P (shift_term V) (shift_term R) (shift_term m)) (membership U) (Succ V)).
Proof.
  pose proof (fresh_all G _ HC) as Hclosed.
  pose proof (renaming _ _ Datatypes.S HV) as Hcarrier.
  pose proof (renaming _ _ Datatypes.S HB) as Hsize.
  pose proof (renaming _ _ Datatypes.S HI) as Hinclude;rewrite included_rename in Hinclude.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _ =>
    assert (Hhead:derives C (Le (Succ (Var 0)) (Succ (shift_term W)))) by
      (eapply transitive;[apply under,here|apply successor_monotone;relax Hcarrier]);
    assert (Hinput:derives C (interpret (operator P (shift_term V) (shift_term R) (shift_term m))
      (ArithmeticInductionSyntax.insert (membership U)) (Succ (shift_term V)))) by apply here
  end.
  assert (E:interpret (operator P (shift_term V) (shift_term R) (shift_term m))
    (ArithmeticInductionSyntax.insert (membership U)) (Succ (shift_term V))=
      formula_of (operator P (shift_term V) (shift_term R) (shift_term m)) (shift_term U) (Succ (shift_term V)))
    by (rewrite membership_insert,interpret_membership;reflexivity).
  match type of Hinput with derives ?C _ =>
    pose proof (eq_rect _ (fun A=>derives C A) Hinput _ E) as Hformula end.
  eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[relax Hclosed|apply forget_successor;exact Hhead]|exact Hhead]|].
  eapply ArithmeticRelativeCarrier.operator_monotone;[relax Hcarrier|relax Hsize|relax Hinclude|].
  eapply ArithmeticPositiveCarrier.monotone;[apply successor_monotone;relax Hcarrier|exact Hformula].
Defined.
Definition included_models G P V W R m S p T U (HV:derives G (Le V W))
  (HB:derives G (Le m p)) (HI:derives G (included R S m))
  (HS:derives G (least (operator P (shift_term V) (shift_term R) (shift_term m)) T (Succ V)))
  (HT:derives G (least (operator P (shift_term W) (shift_term S) (shift_term p)) U (Succ W))) :
  derives G (included T U (Succ V)).
Proof.
  exact (induction G (operator P (shift_term V) (shift_term R) (shift_term m)) (membership U) T (Succ V)
    (membership_bounded U) HS (preservation_law G P V W R m S p U HV HB HI (least_closed _ _ _ _ HT))).
Defined.
Definition normalized_fact G V W R m S p T U op xs (HV:derives G (Le V W))
  (HB:derives G (Le m p)) (HI:derives G (included R S m))
  (HS:derives G (model V R m T (Succ V))) (HT:derives G (model W S p U (Succ W)))
  (HF:derives G (fact T (Succ V) op xs)) : derives G (fact U (Succ W) op xs).
Proof.
  apply and_intro.
  - eapply transitive;[eapply and_left;exact HF|apply successor_monotone;exact HV].
  - eapply use_included;[exact (included_models G program V W R m S p T U HV HB HI HS HT)|
      eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition two_model_fact G V W B C R S T U op xs (HV:derives G (Le V W)) (HB:derives G (Le B C))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HS:derives G (ArithmeticCheckerFacts.model C S (Succ C)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model W S (Succ C) U (Succ W)))
  (HF:derives G (fact T (Succ V) op xs)) : derives G (fact U (Succ W) op xs).
Proof.
  eapply normalized_fact;[exact HV|apply successor_monotone;exact HB|
    exact (ArithmeticModelCarrier.original_included G B C R S HB HR HS)|exact HT|exact HU|exact HF].
Defined.
End ArithmeticRelativeModelCarrier.
Print Assumptions ArithmeticRelativeModelCarrier.preservation_law.
Print Assumptions ArithmeticRelativeModelCarrier.included_models.
Print Assumptions ArithmeticRelativeModelCarrier.two_model_fact.
