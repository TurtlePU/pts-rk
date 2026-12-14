(** Price both projected certificates and recover the same witnesses and four
    component erasures in a common receiver. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds
 ArithmeticLogicalDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From AgreementIntegration Require Import AgreementProductView AgreementProductSelectors AgreementProjectedRows
 AgreementOpeningFrame AgreementChurchSelector AgreementProjectedRanks.
From ManuscriptProjectionCost Require Payload Packet Join Endpoint.
From ManuscriptPricedLift Require Profile.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptHitPricedProjection Require Inputs Field Join Body Copy.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation Q:=Double.ceiling.
Definition dom j h:=Join.height(Inputs.height j)h.
Definition price j h:=Join.height(Inputs.height j)(Succ(dom j h)).
Definition seed n j h:=Add(Succ n)(Add(Q j)(Q(price j h))).
Definition conclusion V H j h n a b c d A B C D:=
 And(Eq a c)(And(Eq b d)(Packet.fields V H V H(Q(price j h))n A B C D)).
Lemma conclusion_ren V H j h n a b c d A B C D f:
 rename_formula f(conclusion V H j h n a b c d A B C D)=
 conclusion(rename_term f V)(rename_term f H)(rename_term f j)(rename_term f h)
 (rename_term f n)(rename_term f a)(rename_term f b)(rename_term f c)(rename_term f d)
 (rename_term f A)(rename_term f B)(rename_term f C)(rename_term f D).
Proof. unfold conclusion;cbn [rename_formula];rewrite Packet.fields_ren;reflexivity. Qed.
Lemma domain_fits G j h:derives G(Le(Q(dom j h))(Q(price j h))).
Proof.
 apply Double.mono. eapply transitive;[apply successor_right,reflexive|].
 eapply transitive;[apply Profile.raw|].
 eapply transitive;[apply (Physical.steps_grow 24)|apply (Physical.steps_grow 13)].
Qed.
Section Fields.
Variables (G:list formula)(p q:nat->term)(n a b c d A B C D L U e j h T R V H:term).
Let z:=seed n j h.
Context (S:supply G p)(O:opening G p q)
 (raw:derives G(model T R(Succ T)))(six:derives G(TypingProgram.model V R(Succ T)H))
 (raw_room:derives G(Le(it 374 z)T))(six_room:derives G(Le(it 36 T)V))
 (ec:derives G(Le e(Q h)))(lp:derives G(Le(prod a b A B)(Q j)))(rp:derives G(Le(prod c d C D)(Q j)))
 (lo:derives G(erases(p 0)(p 1)n(prod a b A B)L))(hi:derives G(erases(p 0)(p 1)n(prod c d C D)U)).
Lemma opened v w (l:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)
 (r:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n c d C D U w)
 (path:derives G(signed(p 0)(p 1)n e(church v)(church w))):
 derives G(Packet.fields V H V H(Q(price j h))n A B C D).
Proof.
 pose(vf:=Inputs.registers _ _ _ _ _ _ _ _ _ _ S l lo lp).
 pose(wf:=Inputs.registers _ _ _ _ _ _ _ _ _ _ S r hi rp).
 pose(select:=fun f=>Field.selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ S l r path ec vf wf).
 pose(body:=Body.codomain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S O l r (vf 3)(wf 3)(select codomain)).
 pose(domain_path:=ManuscriptProjectionCost.Join.enlarge _ _ _ _ _ _ _ _ (domain_fits G j h)(select domain)).
 assert(d1:derives G(Le(Succ n)z))by apply ArithmeticAdditionCancellation.extend_right.
 pose(d0:=transitive _ _ _ _ (successor_right G n n(reflexive _ _))d1).
 assert(jz:derives G(Le(Q j)z))by(eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]).
 assert(pz:derives G(Le(Q(price j h))z))by(eapply transitive;apply ArithmeticDigitBounds.extend_left).
 pose(parts:=Payload.input_parts G a b A B);pose(parts':=Payload.input_parts G c d C D).
 pose(send:=fun k t y (dn:derives G(Le k z))(fee:derives G(Le t(Q j)))(row:derives G(erases(p 0)(p 1)k t y))=>
 ManuscriptProjectionCost.Endpoint.erasure G _ _ _ _ _ _ _ _ _ _ _ _ (original _ _ S)(source _ _ S)raw six raw_room six_room
 (transitive _ _ _ _ dn(ArithmeticTermTowerBounds.increasing 1 G z))(transitive _ _ _ _ fee jz)row).
 apply(Packet.pack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 (send _ _ _ d0(transitive _ _ _ _ (fst parts)lp)(domain_row _ _ _ _ _ _ _ _ _ _ _ _ l))
 (send _ _ _ d0(transitive _ _ _ _ (fst parts')rp)(domain_row _ _ _ _ _ _ _ _ _ _ _ _ r))
 (send _ _ _ d1(transitive _ _ _ _ (snd parts)lp)(codomain_row _ _ _ _ _ _ _ _ _ _ _ _ l))
 (send _ _ _ d1(transitive _ _ _ _ (snd parts')rp)(codomain_row _ _ _ _ _ _ _ _ _ _ _ _ r))).
 - exact(Copy.recycle _ _ _ _ _ _ _ _ _ _ _ _ z _ (large _ _ S)(final _ _ S)raw six raw_room six_room d0 pz domain_path).
 - exact(Copy.recycle _ _ _ _ _ _ _ _ _ _ _ _ z _ (opening_raw _ _ _ O)(output _ _ _ O)raw six raw_room six_room d1 pz body).
Qed.
End Fields.
Theorem fields G p q n a b c d A B C D L U e j h T R V H
 (S:supply G p)(O:opening G p q)(raw:derives G(model T R(Succ T)))(six:derives G(TypingProgram.model V R(Succ T)H))
 (raw_room:derives G(Le(it 374(seed n j h))T))(six_room:derives G(Le(it 36 T)V))
 (ec:derives G(Le e(Q h)))(lp:derives G(Le(prod a b A B)(Q j)))(rp:derives G(Le(prod c d C D)(Q j)))
 (lo:derives G(erases(p 0)(p 1)n(prod a b A B)L))(hi:derives G(erases(p 0)(p 1)n(prod c d C D)U))
 (tree:derives G(signed(p 0)(p 1)n e L U)):
 derives G(conclusion V H j h n a b c d A B C D).
Proof.
 pose(grades:=AgreementProjectedRanks.grades _ _ _ _ _ _ _ _ _ _ _ _ _ _ S lo hi tree).
 apply and_intro;[exact(and_left _ _ _ grades)|apply and_intro;[exact(and_right _ _ _ grades)|]].
 eapply(open_signed_products _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (source _ _ S)lo hi tree).
 intros J f mv K g mg v w t l r mid.
 rewrite !Packet.fields_ren.
 pose(S':=move _ _ _ _ mg(move _ _ _ _ mv S));pose(O':=move_opening _ _ _ _ _ mg(move_opening _ _ _ _ _ mv O)).
 refine(opened K (acted g(acted f p))(acted g(acted f q))(t n)(t a)(t b)(t c)(t d)(t A)(t B)(t C)(t D)(t L)(t U)(t e)(t j)(t h)(t T)(t R)(t V)(t H) S' O' _ _ _ _ _ _ _ _ _ v w l r mid).
 Local Ltac twice mv mg h:=
  let x:=fresh in let y:=fresh in pose proof(mv _ h)as x;
  rewrite ?model_rename,?model_ren,?erases_ren in x;cbn [rename_formula] in x;rewrite ?product_ren,?ArithmeticTermTowerBounds.iterate_rename in x;
  pose proof(mg _ x)as y;rewrite ?model_rename,?model_ren,?erases_ren in y;cbn [rename_formula] in y;rewrite ?product_ren,?ArithmeticTermTowerBounds.iterate_rename in y;exact y.
 - twice mv mg raw.
 - twice mv mg six.
 - twice mv mg raw_room.
 - twice mv mg six_room.
 - exact(mg _ (mv _ ec)).
 - twice mv mg lp.
 - twice mv mg rp.
 - twice mv mg lo.
 - twice mv mg hi.
Qed.
Print Assumptions fields.
