(** The processed wire estimate uses the two literal pass rows and typed
    endpoints. The processed operator and operand may occupy distinct banks. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPositiveRouting Require HitTyping Settings.
From ManuscriptCompactPassInput Require TypedWire HitOperand.
From ManuscriptHitSite Require Site.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Double.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation env:=(nat->term).
Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
Section SiteRows.
Variables (G:list formula)(e a fn arg:env)(h v F L U N x y cf cu c ofn oarg:term).
Context (M:derives G(HitTyping.models e))(s:HitTyping.site G e a h v F L U N x y cf cu c).
Definition operator (row:derives G(Site.child fn(a 0)(a 1)(a 2)ofn F L(HitTyping.product a)(a 13))):
 derives G(Le F(Double.ceiling(e 12))).
Proof.
 pose(p:=fun j=>nth j[e 12;e 13;e 10;e 11;fn 2;fn 3;fn 0;fn 1;e 16;e 17;e 18;e 19;Succ(e 4);a 7;h;Zero;
 F;L;cf;a 0;a 1;a 2;a 9;HitTyping.product a;a 13;a 1;a 2;ofn;HitTyping.product a;a 13]Zero).
 apply(TypedWire.priced G p).
 apply and_intro;[apply and_intro;[exact(Settings.old_raw _ _ M)|exact(Settings.old_typing _ _ M)]|].
 apply and_intro;[apply and_intro;[exact(l _ _ _ row)|exact(l _ _ _(r _ _ _ row))]|].
 apply and_intro;[exact(Settings.phy_raw _ _ M)|].
 apply and_intro;[exact(Settings.phy_pass _ _ M)|].
 apply and_intro;[exact(HitTyping.operator_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ s)|].
 apply and_intro;[exact(l _ _ _(HitTyping.operator _ _ _ _ _ _ _ _ _ _ _ _ _ _ s))|exact(l _ _ _(r _ _ _(r _ _ _(r _ _ _ row))))].
Qed.
Definition operand (row:derives G(Site.child arg(a 0)(a 1)(a 2)oarg U N(a 5)(a 11))):
 derives G(Le U(Double.ceiling(e 12))).
Proof.
 exact(HitOperand.wire G e a h v F L U N x y cf cu c M s (arg 2)(arg 3)(arg 0)(arg 1)
 (a 1)(a 2)oarg(a 5)(a 11)(l _ _ _ row)(l _ _ _(r _ _ _ row))(l _ _ _(r _ _ _(r _ _ _(r _ _ _ row))))).
Qed.
End SiteRows.
Print Assumptions operator.
Print Assumptions operand.
