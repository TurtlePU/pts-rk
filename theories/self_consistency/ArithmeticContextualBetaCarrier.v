(** Enlarge a contextual reduction graph while retaining all witnesses in its two external finite tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDomainDeductions
  ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticFiniteComprehension ArithmeticPositiveSyntax
  ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticPositiveInterpretation
  ArithmeticFiniteRelationInduction ArithmeticPositiveCarrier ArithmeticMembershipInterpretation
  ArithmeticRelativeHornSyntax ArithmeticRelativeCarrier ArithmeticModelCarrier ArithmeticCheckerFacts
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyParallelProgram ArithmeticRelativeModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticContextualBeta.
Module ArithmeticContextualBetaCarrier.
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

Local Notation op:=ArithmeticContextualBeta.relation.
Local Notation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Definition preservation_law G V W R m S p T d N e U
 (HV:derives G (Le V W)) (HB:derives G (Le m p)) (HI:derives G (included R S m))
 (HD:derives G (Le d e)) (HN:derives G (included T N d)) (HC:derives G (closed (op W S p N e) U (Succ W))):
 derives G (preservation (op V R m T d) (membership U) (Succ V)).
Proof.
 pose proof (fresh_all G _ HC) as Hclosed.
 pose proof (renaming _ _ Datatypes.S HV) as Hcarrier.
 pose proof (renaming _ _ Datatypes.S HB) as Hsize.
 pose proof (renaming _ _ Datatypes.S HI) as Hinclude;rewrite included_rename in Hinclude.
 pose proof (renaming _ _ Datatypes.S HD) as Hnormal.
 pose proof (renaming _ _ Datatypes.S HN) as Hnorminclude;rewrite included_rename in Hnorminclude.
 apply all_intro,imp_intro,imp_intro,imp_intro.
 match goal with |-derives ?C _ =>
   assert (Hhead:derives C (Le (Succ (Var 0)) (Succ (shift_term W)))) by
     (eapply transitive;[apply under,here|apply successor_monotone;relax Hcarrier]);
   assert (Hinput:derives C (interpret (op V R m T d) (ArithmeticInductionSyntax.insert (membership U)) (Succ (shift_term V)))) by apply here
 end.
 assert (E:interpret (op V R m T d) (ArithmeticInductionSyntax.insert (membership U)) (Succ (shift_term V))=
 formula_of (op V R m T d) (shift_term U) (Succ (shift_term V))) by (rewrite membership_insert,interpret_membership;reflexivity).
 match type of Hinput with derives ?C _=>pose proof (eq_rect _ (fun A=>derives C A) Hinput _ E) as Hformula end.
 eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[relax Hclosed|apply forget_successor;exact Hhead]|exact Hhead]|].
 eapply or_elim;[exact Hformula| |].
 - apply or_left;eapply or_elim;[apply here| |].
   + apply or_left;eapply ArithmeticRelativeCarrier.operator_monotone;[relax Hcarrier|relax Hnormal|relax Hnorminclude|].
     eapply ArithmeticPositiveCarrier.monotone;[apply successor_monotone;relax Hcarrier|apply here].
   + apply or_right;eapply ArithmeticRelativeCarrier.operator_monotone;[relax Hcarrier|relax Hsize|relax Hinclude|].
     eapply ArithmeticPositiveCarrier.monotone;[apply successor_monotone;relax Hcarrier|apply here].
 - apply or_right;eapply ArithmeticRelativeCarrier.operator_monotone;[relax Hcarrier|relax Hsize|relax Hinclude|].
   eapply ArithmeticPositiveCarrier.monotone;[apply successor_monotone;relax Hcarrier|apply here].
Defined.
Definition lift G V W R m S p T d N e Q Z n t u
 (HV:derives G (Le V W)) (HB:derives G (Le m p)) (HI:derives G (included R S m))
 (HD:derives G (Le d e)) (HN:derives G (included T N d))
 (MQ:derives G (ArithmeticContextualBeta.model V R m T d Q))
 (MZ:derives G (ArithmeticContextualBeta.model W S p N e Z))
 (F:derives G (pass V Q n t u)):derives G (pass W Z n t u).
Proof. assert (I:derives G (included Q Z (Succ V))).
 {eapply (induction G (op V R m T d) (membership Z) Q (Succ V));[apply membership_bounded|exact MQ|
 apply (preservation_law _ V W R m S p T d N e Z HV HB HI HD HN);eapply least_closed;exact MZ]. }
 apply and_intro;[eapply transitive;[eapply and_left;exact F|apply successor_monotone;exact HV]|
 eapply use_included;[exact I|eapply and_left;exact F|eapply and_right;exact F]].
Qed.
End ArithmeticContextualBetaCarrier.
Print Assumptions ArithmeticContextualBetaCarrier.lift.
