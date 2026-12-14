(** Compare the two whole products once and deliver both physical
    projected keys, preserving the original operator and argument sites. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptReachSetup Require Models.
From ManuscriptHitCommon Require Receiver.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptConvertedOperator Require Path.
From ManuscriptPricedSpine Require ProductPath.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptHitPricedProjection Require Endpoint Transfer.
From ManuscriptPricedGeneration Require State OpenFields SpinePrice.
From ManuscriptPricedOneConversion Require Pinned InstallExact.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma fields G e a h U P K M O N B i j k
 (input:State.request G e a h)(dst:Receiver.worlds G U P K M)(fee:le G(State.width e h)U)
 (orig:derives G(model(State.raw_width(e 6)h)O(Succ(State.raw_width(e 6)h))))
 (proj:derives G(TypingProgram.model(State.projected(e 6)h)O(Succ(State.raw_width(e 6)h))N))
 (stored:derives G(Body.stored e(a 10)B i j k))(left:le G(Path.principal e B)(Q h))
 (found:derives G(Transfer.conclusion(State.projected(e 6)h)N h(SpinePrice.height h)(e 6)
   (e 12)(e 13)(a 4)(a 5)(e 10)B(a 6)(a 7))):
 derives G(Pinned.packet e a U K M h(State.bill h)B k).
Proof.
 pose(t:=and_right _ _ _ found).
 eapply(OpenFields.open_rows _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ t));intros J f m aa bb cc dd l r points.
 rewrite Pinned.packet_ren,State.bill_ren.
 pose proof(m _ orig)as ro;rewrite model_rename in ro.
 pose proof(m _ proj)as si;rewrite model_ren in si.
 pose proof(m _ stored)as st;rewrite Body.stored_ren in st.
 pose proof(m _ left)as lp;cbn [rename_formula]in lp;unfold Path.principal in lp;rewrite Body.prod_ren in lp.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 unfold State.projected,State.raw_width in ro,si,points;rewrite !ArithmeticTermTowerBounds.iterate_rename in ro,si,points.
 exact(InstallExact.write J(act f e)(act f a)(rn f h)(rn f U)(rn f P)(rn f K)(rn f M)(rn f O)(rn f N)(rn f B)(rn f i)(rn f j)(rn f k)
 aa bb cc dd l r(State.move _ _ _ _ _ _ m input)(Models.move _ _ _ _ _ _ _ _ _ m dst)cap ro si st lp
 (m _ (and_left _ _ _ found))(m _ (and_left _ _ _ t))points).
Qed.

Theorem compare G e a h U P K M B i j k x y ep
 (input:State.request G e a h)(dst:Receiver.worlds G U P K M)(fee:le G(State.width e h)U)
 (stored:derives G(Body.stored e(a 10)B i j k))(left:le G(Path.principal e B)(Q h))
 (price:le G ep(Q(SpinePrice.height h)))
 (lo:derives G(erases(e 0)(e 1)(e 6)(Path.principal e B)x))
 (hi:derives G(erases(e 0)(e 1)(e 6)(State.full a)y))
 (tree:derives G(Sites.signed(e 0)(e 1)(e 6)ep x y)):
 derives G(Pinned.packet e a U K M h(State.bill h)B k).
Proof.
 pose(src:=State.old _ _ _ _ input).
 eapply(@ManuscriptHitPricedProjection.Endpoint.construct G (e 0)(e 1)(e 2)(e 3)(e 6)(e 12)(e 13)(a 4)(a 5)(e 10)B(a 6)(a 7)x y ep h(SpinePrice.height h)
   (Models.raw src)(Models.six src)price left(State.caller input)lo hi tree);intros J f m O N seed orig proj c0 c1 found.
 rewrite Pinned.packet_ren,State.bill_ren.
 pose proof(m _ stored)as st;rewrite Body.stored_ren in st.
 pose proof(m _ left)as lp;cbn [rename_formula]in lp;unfold Path.principal in lp;rewrite Body.prod_ren in lp.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 exact(fields J(act f e)(act f a)(rn f h)(rn f U)(rn f P)(rn f K)(rn f M)O N(rn f B)(rn f i)(rn f j)(rn f k)
 (State.move _ _ _ _ _ _ m input)(Models.move _ _ _ _ _ _ _ _ _ m dst)cap orig proj st lp found).
Qed.
Print Assumptions compare.
