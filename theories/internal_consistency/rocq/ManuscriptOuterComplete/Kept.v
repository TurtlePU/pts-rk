(** Install the operator and operand witnesses from the two induction
    calls in the retained application writer and its congruence writer. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptHitSite Require Physical.
From ManuscriptOuterWalk Require Children Hit Publish.
From ManuscriptOuterRetained Require Site Endpoint.
From ManuscriptOuterSubject Require Endpoint.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation act f:=(mapped(rename_term f)).
Theorem from_children G e a t (M:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (site:Site.physical G e a t)(op:derives G(Children.fn e a t))(arg:derives G(Children.arg e a t)):
 derives G(Hit.parent e a t).
Proof.
 eapply(Children.read G e a t _ op arg);intros J f m cf l g ef cu v b eu fn u.
 rewrite Hit.parent_ren.
 pose proof(m _ M)as mm;rewrite HitTyping.models_ren in mm.
 pose proof(m _ fund)as ff;rewrite Physical.funds_ren in ff.
 pose(ee:=act f e);pose(aa:=act f a);pose(tt:=Hit.layout(act f t)cf cu v b eu).
 pose(original:=Site.physical_move G J f e a t m site).
 assert(physical:Site.physical J ee aa tt)by(destruct original;constructor;assumption).
 assert(s:Site.input J ee aa tt).
 { constructor;[exact mm|exact ff|exact physical|exact(and_left _ _ _ fn)|exact(and_left _ _ _ u)|
    exact(and_left _ _ _(and_right _ _ _ u))|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ fn)))|
    exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ u)))|exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ u)))]. }
 pose(typed:=ManuscriptOuterRetained.Endpoint.from_site J ee aa tt s).
 pose(signed:=ManuscriptOuterSubject.Endpoint.subject J ee aa tt l g ef s
   (and_left _ _ _(and_right _ _ _ fn))(and_right _ _ _(and_right _ _ _(and_right _ _ _ fn)))).
 exact(Publish.join _ _ _ _ _ _ _ _ _ _ _ _ typed signed).
Qed.
Print Assumptions from_children.
