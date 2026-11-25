(** Paired-environment facts follow the existing relative least-model
    inclusion law. The environment carrier need not grow with its readbacks. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticPositiveMonotonicity
 ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticCheckerFacts ArithmeticEnvironmentReadbackProgram.
Module ArithmeticEnvironmentReadbackCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
 ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity
 ArithmeticEnvironmentReadbackProgram.ArithmeticEnvironmentReadbackProgram.
Definition fact_inclusion G Y Z T m U p I J n E F d
 (HY:derives G (Le Y Z)) (HM:derives G (Le m p))
 (HI:derives G (included T U m))
 (MI:derives G (model Y T m I (Succ Y)))
 (MJ:derives G (model Z U p J (Succ Z)))
 (HF:derives G (fact I (Succ Y) n E F d)) : derives G (fact J (Succ Z) n E F d).
Proof.
 apply and_intro.
 - eapply transitive;[eapply and_left;exact HF|apply successor_monotone;exact HY].
 - eapply use_included;[exact (ArithmeticRelativeModelCarrier.included_models G program Y Z T m U p I J HY HM HI MI MJ)|
   eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition normal_models G Y B C V W R S T U I J n E F d
 (HB:derives G (Le B C)) (HV:derives G (Le V W))
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model C S (Succ C)))
 (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)))
 (MU:derives G (ArithmeticNormalizedFacts.model W S (Succ C) U (Succ W)))
 (MI:derives G (model Y T (Succ V) I (Succ Y)))
 (MJ:derives G (model Y U (Succ W) J (Succ Y)))
 (HF:derives G (fact I (Succ Y) n E F d)) : derives G (fact J (Succ Y) n E F d).
Proof.
 eapply fact_inclusion;[apply reflexive|apply successor_monotone;exact HV| |exact MI|exact MJ|exact HF].
 eapply ArithmeticRelativeModelCarrier.included_models;
 [exact HV|apply successor_monotone;exact HB|
 exact (ArithmeticModelCarrier.original_included G B C R S HB MR MS)|exact MT|exact MU].
Defined.
End ArithmeticEnvironmentReadbackCarrier.
Print Assumptions ArithmeticEnvironmentReadbackCarrier.normal_models.
