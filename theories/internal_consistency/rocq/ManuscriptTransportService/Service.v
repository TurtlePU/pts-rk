(** Source-only dispatch for the two equality binders. *)
From Stdlib Require Import List.
From ManuscriptTransportService Require AtSource AtDigit.
From ManuscriptTransportDigits Require Endpoint.
From ManuscriptSignedBinders Require Transport.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Theorem from_public (agree : AtSource.agreement) : Transport.service.
Proof.
  intros b G e a p q u lhs rhs data old changed _ _.
  eapply (Endpoint.physical G b e a p q u _ data).
  intros J f m lo low high children.
  pose proof (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m old) as l.
  pose proof (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m changed) as r.
  rewrite ArithmeticBinaryConstructors.binary_rename,Transport.subject_ren in l,r.
  exact (AtDigit.from_ports agree J b (act f e) (act f a) (rename_term f p)
    (rename_term f q) (rename_term f u) lo (rename_term f lhs) (rename_term f rhs)
    (Transport.move G J f b e a p q u m data) l r low high children).
Qed.
Print Assumptions from_public.
