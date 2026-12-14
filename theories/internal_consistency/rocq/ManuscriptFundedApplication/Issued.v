(** Install the exact raw destination context alongside the child syntax. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFormationGraph Require CutBranches CutState.
From ManuscriptFundedFrame Require Frame Port.
From ManuscriptFundedApplication Require Ports.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Definition port G mode e v s tape c j y
 (state:derives G(CutState.ready Frame.rel mode e v s))(setup:derives G(CutBranches.setup e))
 (same:derives G(Eq(e 5)(e 0)))(less:derives G(Le(e 1)(e 0)))
 (issued:Ports.issued G mode e v tape c j y):CutBranches.port G Frame.rel mode e v c j y.
Proof.
 destruct issued as [w m fields num ctx src edge out paid prefix syntax].
 exact(Port.port G mode e v s c j y tape state setup same src less out paid
 (Frame.request G mode e w tape j y(v 6)m fields prefix syntax num ctx)).
Defined.
Print Assumptions port.
