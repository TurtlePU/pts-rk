(** Both projections are obtained from the one real conversion. The old
    classifier and the signed witness occupy slots zero and three. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptPricedErasure Require Price.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptConvertedOperator Require Path.
From ManuscriptHitGeneration Require Principal.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptFiringDomain Require Funding.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptPricedGeneration Require State SpinePrice.
From ManuscriptPricedOneConversion Require Conversion Lambda Project Pinned.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition shape a A0 ca cb A b B k ep:=Conversion.shape a A0(Lambda.key ca cb A b B k)ep.
Lemma shape_ren a A0 ca cb A b B k ep f:rename_formula f(shape a A0 ca cb A b B k ep)=
 shape(act f a)(rn f A0)(rn f ca)(rn f cb)(rn f A)(rn f b)(rn f B)(rn f k)(rn f ep).
Proof. unfold shape;rewrite Conversion.shape_ren,Lambda.key_ren;reflexivity. Qed.
Lemma at_lambda G e a h U P K M ca cb A b B k T t x y
 (input:State.request G e a h)(dst:Receiver.worlds G U P K M)(fee:le G(State.width e h)U)
 (pair:derives G(Lambda.pair e(Lambda.key ca cb A b B k)T))
 (child:le G(Lambda.key ca cb A b B k)(a 10))(left:le G T(Q h))(cheap:le G t(Q h))
 (lo:derives G(erases(e 0)(e 1)(e 6)T x))(hi:derives G(erases(e 0)(e 1)(e 6)(State.full a)y))
 (tree:derives G(Sites.signed(e 0)(e 1)(e 6)t x y)):
 derives G(Pinned.packet e a U K M h(State.bill h)B k).
Proof.
 pose(src:=State.old _ _ _ _ input);pose(mods:=and_intro _ _ _ (Models.six src)(Models.labels src)).
 eapply(Lambda.open_key G e ca cb A b B k T(a 10)_ mods pair child);intros J f m i j stored product.
 rewrite Pinned.packet_ren,State.bill_ren.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 pose proof(m _ lo)as l;rewrite erases_ren in l.
 pose proof(m _ hi)as r;rewrite erases_ren in r;unfold State.full in r;rewrite Body.prod_ren in r.
 pose proof(m _ tree)as eqn;unfold Sites.signed in eqn;rewrite fact_rename in eqn.
 apply(Project.compare J(act f e)(act f a)(rn f h)(rn f U)(rn f P)(rn f K)(rn f M)(rn f B)i j(rn f k)(rn f x)(rn f y)(rn f t)
 (State.move _ _ _ _ _ _ m input)(Models.move _ _ _ _ _ _ _ _ _ m dst)cap stored).
 - eapply left_equality;[apply symmetry;exact product|exact(m _ left)].
 - eapply transitive;[exact(m _ cheap)|apply Double.mono;eapply transitive;[apply Price.below|apply Physical.steps_grow]].
 - exact(transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ product)l).
 - exact r.
 - exact eqn.
Qed.
Theorem in_receiver G e a h U P K M A0 ca cb A b B k ep
 (input:State.request G e a h)(dst:Receiver.worlds G U P K M)(fee:le G(State.width e h)U)
 (key:derives G(shape a A0 ca cb A b B k ep)):
 derives G(Pinned.packet e a U K M h(State.bill h)B k).
Proof.
 pose(fn:=Lambda.key ca cb A b B k).
 pose(part:=Conversion.component G a A0 fn ep).
 pose(child:=part 2 key ltac:(lia)).
 pose(left:=transitive _ _ _ _(part 0 key ltac:(lia))(State.opfit input)).
 pose(price:=transitive _ _ _ _(part 3 key ltac:(lia))(State.opfit input)).
 eapply(Conversion.open_key G e a h A0 fn ep _ input key);intros J f m x y pair lo hi tree.
 rewrite Pinned.packet_ren,State.bill_ren.
 unfold fn in pair;rewrite Lambda.key_ren in pair.
 pose proof(m _ child)as ch;change(le J(rn f fn)(rn f(a 10)))in ch;unfold fn in ch;rewrite Lambda.key_ren in ch.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 exact(at_lambda J(act f e)(act f a)(rn f h)(rn f U)(rn f P)(rn f K)(rn f M)(rn f ca)(rn f cb)(rn f A)(rn f b)(rn f B)(rn f k)
 (rn f A0)(rn f ep)x y(State.move _ _ _ _ _ _ m input)(Models.move _ _ _ _ _ _ _ _ _ m dst)cap pair ch(m _ left)(m _ price)lo hi tree).
Qed.
Theorem from_models G e a h U P K M A0 ca cb A b B k ep
 (raw:derives G(model(e 2)(e 3)(Succ(e 2))))(models:derives G(Body.models e))
 (op:derives G(Principal.operator e a))(arg:derives G(Principal.operand e a))
 (dn:derives G(fact(e 3)(Succ(e 2))Natural[a 4;a 8]))(cn:derives G(fact(e 3)(Succ(e 2))Natural[a 5;a 9]))
 (opfit:le G(a 10)(Q h))(argfit:le G(a 11)(Q h))(caller:le G(State.full a)(Q h))
 (dst:Receiver.worlds G U P K M)(fee:le G(State.width e h)U)
 (key:derives G(shape a A0 ca cb A b B k ep)):
 derives G(Pinned.packet e a U K M h(State.bill h)B k).
Proof.
 eapply(Funding.prepare G e _ raw models);intros J f T m resources.
 rewrite Pinned.packet_ren,State.bill_ren.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 pose proof(m _ op)as o;rewrite Principal.operator_ren in o.
 pose proof(m _ arg)as v;unfold Principal.operand in v;rewrite TypedCap.paired_ren in v.
 pose proof(m _ dn)as an;pose proof(m _ cn)as bn;rewrite fact_rename in an,bn.
 pose proof(m _ caller)as c;cbn [rename_formula]in c;unfold State.full in c;rewrite Body.prod_ren in c.
 pose proof(m _ key)as code;rewrite shape_ren in code.
 exact(in_receiver J(Funding.spine(act f e)T)(act f a)(rn f h)(rn f U)(rn f P)(rn f K)(rn f M)(rn f A0)(rn f ca)(rn f cb)(rn f A)(rn f b)(rn f B)(rn f k)(rn f ep)
 (State.Build_request _ _ _ _ resources o v an bn(m _ opfit)(m _ argfit)c)
 (Models.move _ _ _ _ _ _ _ _ _ m dst)cap code).
Qed.
Print Assumptions from_models.
