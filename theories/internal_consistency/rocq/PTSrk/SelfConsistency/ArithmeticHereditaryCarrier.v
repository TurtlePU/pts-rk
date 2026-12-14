(** Hereditary graph inclusion uses the generic proved relative-model law. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation
  ArithmeticPositiveMonotonicity ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts.
Module ArithmeticHereditaryCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.
Definition fact_inclusion G V W R m S p T U op xs (HV:derives G (Le V W))
  (HB:derives G (Le m p)) (HI:derives G (included R S m))
  (HS:derives G (model V R m T (Succ V))) (HT:derives G (model W S p U (Succ W)))
  (HF:derives G (fact T (Succ V) op xs)) : derives G (fact U (Succ W) op xs).
Proof.
  apply and_intro.
  - eapply transitive;[eapply and_left;exact HF|apply successor_monotone;exact HV].
  - eapply use_included;[exact (ArithmeticRelativeModelCarrier.included_models G program V W R m S p T U HV HB HI HS HT)|
      eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition two_model_fact G V W B C R S T U op xs (HV:derives G (Le V W)) (HB:derives G (Le B C))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HS:derives G (ArithmeticCheckerFacts.model C S (Succ C)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model W S (Succ C) U (Succ W)))
  (HF:derives G (fact T (Succ V) op xs)) : derives G (fact U (Succ W) op xs).
Proof.
  eapply fact_inclusion;[exact HV|apply successor_monotone;exact HB|
    exact (ArithmeticModelCarrier.original_included G B C R S HB HR HS)|exact HT|exact HU|exact HF].
Defined.
End ArithmeticHereditaryCarrier.
Print Assumptions ArithmeticHereditaryCarrier.fact_inclusion.
Print Assumptions ArithmeticHereditaryCarrier.two_model_fact.
