(** Combine the two genuine projected equations with the original
    principal body. Retain the same body key and both grade identities. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptConvertedOperator Require Path.
From ManuscriptFiringDomain Require Firing.
From ManuscriptProjectionCost Require Payload.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPassCertificateCost Require Double.
From AgreementIntegration Require AgreementRebase.
From ManuscriptPricedGeneration Require Domain State OpenFields Result.
From ManuscriptPricedOneConversion Require Pinned.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Local Abbreviation Q:=Double.ceiling. Local Abbreviation le G n m:=(derives G(Le n m)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Theorem write G e a h U P K M O N B i j k aa bb cc dd l r
 (input:State.request G e a h)(dst:Receiver.worlds G U P K M)(fee:le G(State.width e h)U)
 (orig:derives G(model(State.raw_width(e 6)h)O(Succ(State.raw_width(e 6)h))))
 (proj:derives G(TypingProgram.model(State.projected(e 6)h)O(Succ(State.raw_width(e 6)h))N))
 (stored:derives G(Body.stored e(a 10)B i j k))(left:le G(Path.principal e B)(Q h))
 (de:derives G(Eq(e 12)(a 4)))(ce:derives G(Eq(e 13)(a 5)))
 (rows:OpenFields.physical G(State.projected(e 6)h)N(e 6)(e 10)B(a 6)(a 7)(Q(State.bill h))aa bb cc dd l r):
 derives G(Pinned.packet e a U K M h(State.bill h)B k).
Proof.
 destruct rows as [ca cc0 cb cd dom fam lfit rfit].
 pose(old:=State.old _ _ _ _ input);pose(sizes:=State.covers G e h);pose(z:=State.base e h).
 pose(inc:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G z)fee).
 pose(w:=State.output_raw G e h);pose(v:=State.output_six G e h).
 pose(copy:=fun k0 xs=>AgreementRebase.store G _ _ _ _ _ _ _ _ k0 xs orig(Models.raw dst)
 (transitive _ _ _ _ w inc)proj(Models.six dst)(transitive _ _ _ _ v inc)).
 pose(nums:=L _ _ _(R _ _ _ stored)).
 pose(di:=Firing.decoded _ _ _ _ _ _ _ (Models.raw old)de(L _ _ _ nums)(State.dn input)).
 pose(dj:=Firing.decoded _ _ _ _ _ _ _ (Models.raw old)ce(L _ _ _(R _ _ _ nums))(State.cn input)).
 pose(arg:=Firing.grade _ _ _ _ _ _ _ _ _ _ _ _ _ _ di(State.operand input)).
 pose(typed_arg:=Domain.write G _ _ _ _ _ _ _ _ _ _ U P K M z _ _ _ _ _ _ _ _ _ _ _ _ old orig proj dst sizes w v fee arg ca cc0 dom).
 pose(typed_body:=Receiver.pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ old dst (Receiver.larger _ _ _ _ _ _ sizes inc)(R _ _ _(R _ _ _ stored))).
 pose(pa:=fst(Payload.input_parts G(e 12)(e 13)(e 10)B));pose(pc:=fst(Payload.input_parts G(a 4)(a 5)(a 6)(a 7))).
 pose(familyfit:=transitive _ _ _ _ (snd(Payload.input_parts G(e 12)(e 13)(e 10)B))left).
 pose(height:=Add h(State.bill h)).
 pose(at_h:=Double.mono _ _ _(ArithmeticAdditionCancellation.extend_right G h(State.bill h))).
 pose(at_g:=Double.mono _ _ _(ArithmeticDigitBounds.extend_left G h(State.bill h))).
 pose(keyfit:=Domain.charge G height (a 6)(e 10)(a 11)l
   (transitive _ _ _ _ pc(transitive _ _ _ _ (State.caller input)at_h))
   (transitive _ _ _ _ pa(transitive _ _ _ _ left at_h))
   (transitive _ _ _ _ (State.argfit input)at_h)(transitive _ _ _ _ lfit at_g)).
 pose(short:=L _ _ _ stored);pose(bfit:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ short)(State.opfit input)).
 pose(typing:=L _ _ _ typed_body).
 pose(ca':=copy _ _ ca);pose(cc':=copy _ _ cc0);pose(cb':=copy _ _ cb);pose(cd':=copy _ _ cd);
 pose(dom':=copy _ _ dom);pose(fam':=copy _ _ fam).
 apply(Pinned.put G e a U K M h(State.bill h)B k(fields[B;i;j;k;aa;cc;l;bb;dd;r](fun _=>Zero))).
 - intros [|[|[|[|[|[|[|[|[|[|idx]]]]]]]]]] bound;try lia;
 first[exact(Workspace.field _ _ _ _ _ 5 typing)|exact(Workspace.field _ _ _ _ _ 6(L _ _ _ typed_arg))|
 exact(Workspace.field _ _ _ _ _ 6 typing)|exact(Workspace.field _ _ _ _ _ 3 typing)|
 exact(Workspace.field _ _ _ _ _ 2 ca')|exact(Workspace.field _ _ _ _ _ 2 cc')|exact(Workspace.field _ _ _ _ _ 1 dom')|
 exact(Workspace.field _ _ _ _ _ 2 cb')|exact(Workspace.field _ _ _ _ _ 2 cd')|exact(Workspace.field _ _ _ _ _ 1 fam')].
 - unfold Pinned.rows,Result.rows;cbn [fold_right].
   repeat first [exact typed_body|exact typed_arg|exact de|exact ce|exact di|exact dj|exact short|exact bfit|exact keyfit|
    exact lfit|exact rfit|exact familyfit|exact ca'|exact cc'|exact dom'|exact cb'|exact cd'|exact fam'|apply and_intro|apply eq_reflexivity].
 - apply eq_reflexivity.
 - apply eq_reflexivity.
Qed.
Print Assumptions write.
