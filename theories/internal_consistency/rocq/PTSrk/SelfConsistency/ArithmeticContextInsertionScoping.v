(** Raw Context and its source-dependent envelope are preserved together.
    The lifted declaration scope is derived from the actual Shift certificate,
    independently of target Typing or Wf. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticCallSyntax
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
  ArithmeticModelCarrier ArithmeticContextConstructors ArithmeticShiftEnvelopes ArithmeticShiftEnvelopeAgreement ArithmeticShiftOutputScope
  ArithmeticContextInsertionBounds ArithmeticContextInsertionCarrier ArithmeticCallBounds.
Module ArithmeticContextInsertionScoping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticContextInsertionBounds.ArithmeticContextInsertionBounds ArithmeticContextInsertionCarrier.ArithmeticContextInsertionCarrier.
Import ArithmeticCallBounds.ArithmeticCallBounds.
Definition base_scoped G W T seed n D A (HM:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit seed) W)) (HN:derives G (Le (Succ n) seed))
  (HD:derives G (Le D seed)) (HA:derives G (Le A seed))
  (HP:derives G (fact T (Succ W) Context [n;D])) (HS:derives G (fact T (Succ W) Scope [n;A])) :
  derives G (And (envelope (exponent seed D) (binary GExtend D A))
    (fact T (Succ W) Context [Succ n;binary GExtend D A])).
Proof.
  pose proof (base G seed D A HA) as HE.
  apply and_intro;[exact HE|].
  eapply ArithmeticContextConstructors.extension;[exact HM|exact HP|exact HS|].
  eapply transitive;[exact (context_head G seed (Succ n) D (binary GExtend D A) HN HD HE)|exact HC].
Defined.
Definition lift_scoped G C R Z S W T seed n D A E B k
  (MR:derives G (model C R (Succ C))) (MS:derives G (model Z S (Succ Z))) (MT:derives G (model W T (Succ W)))
  (CS:derives G (Le (ArithmeticShiftEnvelopes.limit C) Z)) (CT:derives G (Le Z W))
  (CW:derives G (Le (limit seed) W)) (HN:derives G (Le (Succ (Succ n)) seed))
  (HD:derives G (Le (binary GExtend D A) seed)) (HK:derives G (Le k n))
  (HP:derives G (fact T (Succ W) Context [Succ n;E]))
  (HE:derives G (envelope (exponent seed D) E))
  (HA:derives G (fact R (Succ C) Scope [n;A]))
  (HB:derives G (fact S (Succ Z) Shift [k;A;B])) :
  derives G (And (envelope (exponent seed (binary GExtend D A)) (binary GExtend E B))
    (fact T (Succ W) Context [Succ (Succ n);binary GExtend E B])).
Proof.
  pose proof (ArithmeticShiftEnvelopeAgreement.output_bound G C R Z S n k A B MR MS CS HK HA HB) as HEA.
  assert (HEN:derives G (envelope (exponent seed (binary GExtend D A)) (binary GExtend E B))).
  { eapply lifted;[do 2 apply forget_successor;exact HN|exact HE|exact HEA]. }
  apply and_intro;[exact HEN|].
  eapply ArithmeticContextConstructors.extension;[exact MT|exact HP| |].
  - eapply ArithmeticModelCarrier.original_fact;[exact CT|exact MS|exact MT|].
    exact (ArithmeticShiftOutputScope.output_scope G C R Z S n k A B MR MS CS HK HA HB).
  - eapply transitive;[exact (context_head G seed (Succ (Succ n)) (binary GExtend D A) (binary GExtend E B) HN HD HEN)|exact CW].
Defined.
End ArithmeticContextInsertionScoping.
Print Assumptions ArithmeticContextInsertionScoping.base_scoped.
Print Assumptions ArithmeticContextInsertionScoping.lift_scoped.
