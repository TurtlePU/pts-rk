(** Install the two chosen child keys and their forward equations at the
    literal firing site, and publish the parent at the old dependent type. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Principal.
From ManuscriptHitSite Require Physical.
From ManuscriptHitCommon Require Edge.
From ManuscriptPassCertificateCost Require Composition.
From ManuscriptPricedFire Require Frame.
From ManuscriptPricedNested Require Signed.
From ManuscriptConversionCaller Require Caller Packet.
From ManuscriptOuterWalk Require Answer Children Publish.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition parent (e a t:env):=Answer.result e(a 0)(a 1)(a 2)(HitTyping.app_cert a)
 (TypingProgram.ap(a 7)(a 8))(t 6)(t 7)(a 14)(a 12).
Lemma parent_ren e a t f:rename_formula f(parent e a t)=parent(act f e)(act f a)(act f t).
Proof. unfold parent;rewrite Answer.result_ren,Principal.cert_ren;unfold TypingProgram.ap;rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition layout (t:env) cf cu l r ep:=ManuscriptPricedFire.Frame.wires
 (t 0)(t 1)(t 2)(t 3)(t 4)(t 5)(t 6)(t 7)(t 8)(t 9)(t 10)cf cu l r ep.
Definition path l r ep (i:nat):=match i with 9=>l|10=>r|11=>ep|_=>Zero end.
Lemma publish G e a t l r ep (frame:ManuscriptPricedFire.Frame.input G e a t)
 (edge:derives G(Edge.rows(e 6)(e 7)(a 0)(a 7)(t 2)l r ep))
 (cost:derives G(Composition.ticket(e 20)(a 9)ep)):
 derives G(And(parent e a t)(Packet.packet e a t)).
Proof.
 pose(typed:=Caller.from_hit _ _ _ _ frame).
 pose(signed:=Signed.forward _ e a t(path l r ep)frame(and_intro _ _ _ edge cost)).
 exact(and_intro _ _ _ (Publish.join _ _ _ _ _ _ _ _ _ _ _ _ typed signed)(Packet.join _ _ _ _ frame typed)).
Qed.
Theorem from_children G e a t (M:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (site:ManuscriptPricedFire.Frame.hit G e a t)(op:derives G(Children.fn e a t))(arg:derives G(Children.arg e a t)):
 derives G(And(parent e a t)(Packet.packet e a t)).
Proof.
 eapply(Children.read G e a t _ op arg);intros J f m cf l g ef cu v b eu fn u.
 cbn [rename_formula];rewrite parent_ren,Packet.packet_ren.
 pose proof(m _ M)as mm;rewrite HitTyping.models_ren in mm.
 pose proof(m _ fund)as ff;rewrite Physical.funds_ren in ff.
 pose(ee:=act f e);pose(aa:=act f a);pose(tt:=layout(act f t)cf cu v b eu).
 pose(physical:=ManuscriptHitSite.Physical.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m site).
 assert(frame:ManuscriptPricedFire.Frame.input J ee aa tt).
 { constructor;[exact mm|exact ff|exact physical|exact(and_left _ _ _ fn)|exact(and_left _ _ _ u)|
    exact(and_left _ _ _(and_right _ _ _ u))|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ fn)))|
    exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ u)))|exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ u)))]. }
 exact(publish J ee aa tt l g ef frame(and_left _ _ _(and_right _ _ _ fn))
   (and_right _ _ _(and_right _ _ _(and_right _ _ _ fn)))).
Qed.
Print Assumptions from_children.
