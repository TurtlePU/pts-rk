(** Joint pass preservation at the old classifier and grade. The two
    output tickets are both charged to the incoming typing certificate. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptOuterWalk Require Rules Answer Driver.
From ManuscriptOuterIdentity Require Zero.
From ManuscriptOuterNodes Require Atomic Lambda.
From ManuscriptOuterComplete Require Application.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.

Lemma cases k (member:In k TypingViews.types):Rules.positive k.
Proof.
 destruct k;try solve[exfalso;cbn in member;intuition discriminate].
 - exact Atomic.sort.
 - exact Atomic.variable.
 - exact Atomic.product.
 - exact ManuscriptOuterNodes.Lambda.abstraction.
 - exact ManuscriptOuterComplete.Application.positive.
 - exact Atomic.conversion.
Qed.

Theorem run G e n D E old s h T g x y count
 (fund:derives G(RoundBudget.funding e))(models:derives G(HitTyping.models e))
 (pair:derives G(HitTyping.incoming e n D E old s h T g))
 (pass:derives G(HitTyping.pass e s h x y count)):
 derives G(ManuscriptOuterWalk.Answer.result e n D E old s x y T g).
Proof.
 exact(ManuscriptOuterWalk.Driver.run ManuscriptOuterIdentity.Zero.from_pass cases G e n D E old s h T g x y count fund models pair pass).
Qed.
Print Assumptions run.
