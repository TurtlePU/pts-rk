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
From ManuscriptPricedGeneration Require State Result Install OpenFields SpinePrice.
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
 derives G(Result.result e a U K M h(State.bill h)).
Proof.
 pose(t:=and_right _ _ _ found).
 eapply(OpenFields.open_rows _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ t));intros J f m aa bb cc dd l r points.
 rewrite Result.result_ren,State.bill_ren.
 pose proof(m _ orig)as ro;rewrite model_rename in ro.
 pose proof(m _ proj)as si;rewrite model_ren in si.
 pose proof(m _ stored)as st;rewrite Body.stored_ren in st.
 pose proof(m _ left)as lp;cbn [rename_formula]in lp;unfold Path.principal in lp;rewrite Body.prod_ren in lp.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 unfold State.projected,State.raw_width in ro,si,points;rewrite !ArithmeticTermTowerBounds.iterate_rename in ro,si,points.
 exact(Install.write J(act f e)(act f a)(rn f h)(rn f U)(rn f P)(rn f K)(rn f M)(rn f O)(rn f N)(rn f B)(rn f i)(rn f j)(rn f k)
 aa bb cc dd l r(State.move _ _ _ _ _ _ m input)(Models.move _ _ _ _ _ _ _ _ _ m dst)cap ro si st lp
 (m _ (and_left _ _ _ found))(m _ (and_left _ _ _ t))points).
Qed.

Lemma paths G e a h U P K M S R H B i j k x y t
 (input:State.request G e a h)(dst:Receiver.worlds G U P K M)(fee:le G(State.width e h)U)
 (raw:derives G(model S R(Succ S)))(six:derives G(TypingProgram.model S R(Succ S)H))
 (stored:derives G(Body.stored e(a 10)B i j k))(left:le G(Path.principal e B)(Q h))
 (lo:derives G(erases S H(e 6)(Path.principal e B)x))(hi:derives G(erases S H(e 6)(State.full a)y))
 (tree:derives G(Sites.signed S H(e 6)t x y))(shape:derives G(ProductPath.source(a 10)y t)):
 derives G(Result.result e a U K M h(State.bill h)).
Proof.
 pose(ec:=SpinePrice.key _ _ _ _ _ _ _ _ _ _ raw six hi shape(State.opfit input)(State.caller input)).
 eapply(@ManuscriptHitPricedProjection.Endpoint.construct G S H S R(e 6)(e 12)(e 13)(a 4)(a 5)(e 10)B(a 6)(a 7)x y t h(SpinePrice.height h)
   raw six ec left(State.caller input)lo hi tree);intros J f m O N seed orig proj c0 c1 found.
 rewrite Result.result_ren,State.bill_ren.
 pose proof(m _ stored)as st;rewrite Body.stored_ren in st.
 pose proof(m _ left)as lp;cbn [rename_formula]in lp;unfold Path.principal in lp;rewrite Body.prod_ren in lp.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 exact(fields J(act f e)(act f a)(rn f h)(rn f U)(rn f P)(rn f K)(rn f M)O N(rn f B)(rn f i)(rn f j)(rn f k)
 (State.move _ _ _ _ _ _ m input)(Models.move _ _ _ _ _ _ _ _ _ m dst)cap orig proj st lp found).
Qed.

Theorem products G e a h U P K M S R H B i j k
 (input:State.request G e a h)(dst:Receiver.worlds G U P K M)(fee:le G(State.width e h)U)
 (raw:derives G(model S R(Succ S)))(six:derives G(TypingProgram.model S R(Succ S)H))
 (stored:derives G(Body.stored e(a 10)B i j k))(left:le G(Path.principal e B)(Q h))
 (got:derives G(ProductPath.path S H(e 6)(a 10)(Path.principal e B)(State.full a))):
 derives G(Result.result e a U K M h(State.bill h)).
Proof.
 eapply(ProductPath.read _ _ _ _ _ _ _ _ got);intros J f m x y t lo hi tree shape.
 rewrite Result.result_ren,State.bill_ren.
 pose proof(m _ raw)as ro;rewrite model_rename in ro;pose proof(m _ six)as si;rewrite model_ren in si.
 pose proof(m _ stored)as st;rewrite Body.stored_ren in st.
 pose proof(m _ left)as lp;cbn [rename_formula]in lp;unfold Path.principal in lp,lo;rewrite Body.prod_ren in lp,lo.
 unfold State.full in hi;rewrite Body.prod_ren in hi.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 exact(paths J(act f e)(act f a)(rn f h)(rn f U)(rn f P)(rn f K)(rn f M)(rn f S)(rn f R)(rn f H)
 (rn f B)(rn f i)(rn f j)(rn f k)x y t(State.move _ _ _ _ _ _ m input)(Models.move _ _ _ _ _ _ _ _ _ m dst)
 cap ro si st lp lo hi tree shape).
Qed.
Print Assumptions products.
