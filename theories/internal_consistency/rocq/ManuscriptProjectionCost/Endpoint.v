(** Compact representatives of both product fields in one caller-owned six
    table. The budget reads only the two full product codes, depth and input
    signed certificate. The auxiliary projection has the usual scratch supply. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticLogicalDeductions ArithmeticCallBounds ArithmeticExponentLaws ArithmeticSuccessorDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From AgreementIntegration Require Import AgreementProductView AgreementProductSelectors AgreementProjectedRows AgreementOpeningFrame AgreementChurchSelector AgreementOpenAbstraction.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptErasureLifting Require Compact Donor.
From ManuscriptProjectionCost Require Projected Payload Bare Packet Join Receiver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma erasure G O S W F T R V H n t y z
 (old:derives G(model W F(Succ W)))(src:derives G(TypingProgram.model O F(Succ W)S))
 (raw:derives G(model T R(Succ T)))(six:derives G(TypingProgram.model V R(Succ T)H))
 (room:derives G(Le(it 374 z)T))(fund:derives G(Le(it 36 T)V))(depth:derives G(Le n(it 1 z)))(cost:derives G(Le t z))
 (edge:derives G(erases O S n t y)):derives G(erases V H n t y).
Proof.
 pose(a:=fun i=>nth i[O;S;W;F;it 3 z;T;R;V;H]Zero).
 pose(size:=ArithmeticTermTowerBounds.sum_bound G n t(it 1 z)depth(transitive _ _ _ _ cost(ArithmeticTermTowerBounds.increasing 1 G z))).
 assert(U:derives G(Le(Donor.width(it 3 z))T)).
 { eapply transitive;[exact(Donor.width_height _ _)|];eapply transitive;[|exact room];apply(ArithmeticTermTowerBounds.height_monotone 291 374);lia. }
 pose(K:=transitive _ _ _ _ U(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 36 G T)fund)).
 exact(and_left _ _ _ (Compact.same G a n t y (and_intro _ _ _ src(and_intro _ _ _ old(and_intro _ _ _ raw(and_intro _ _ _ six(and_intro _ _ _ U K)))))size edge)).
Qed.
Section Fields.
Variables (G:list formula)(p q:nat->term)(n a b c d A B C D L U e z T R V H:term).
Context (h:supply G p)(o:opening G p q)
 (raw:derives G(model T R(Succ T)))(six:derives G(TypingProgram.model V R(Succ T)H))
 (raw_room:derives G(Le(it 374 z)T))(six_room:derives G(Le(it 36 T)V))
 (depth:derives G(Le n z))(ec:derives G(Le e z))(lp:derives G(Le(prod a b A B)z))(rp:derives G(Le(prod c d C D)z))
 (lo:derives G(erases(p 0)(p 1)n(prod a b A B)L))(hi:derives G(erases(p 0)(p 1)n(prod c d C D)U)).
Lemma opened v w (l:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)
 (r:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n c d C D U w)
 (eqn:derives G(signed(p 0)(p 1)n e(church v)(church w))):
 derives G(Packet.fields V H V H(it 219 z)n A B C D).
Proof.
 pose(vf:=Payload.physical _ _ _ _ _ _ _ _ _ _ h l lo lp);pose(wf:=Payload.physical _ _ _ _ _ _ _ _ _ _ h r hi rp).
 pose(grow:=ArithmeticTermTowerBounds.height_monotone 32 56 ltac:(lia) G z).
 pose(select:=fun f=>Projected.projected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h l r eqn f (it 56 z)vf wf
 (transitive _ _ _ _ (Payload.selector_bound G f z)grow)(transitive _ _ _ _ ec(ArithmeticTermTowerBounds.increasing 56 G z))).
 pose(cod:=Bare.codomain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h o l r (vf 3)(wf 3)(transitive _ _ _ _ (Payload.fresh_bound G z)grow)(select codomain)).
 pose(dom:=Join.enlarge _ _ _ _ _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 136 219 ltac:(lia) G z)(select domain)).
 pose(dl:=transitive _ _ _ _ depth(ArithmeticTermTowerBounds.increasing 219 G z)).
 assert(cl:derives G(Le(Succ n)(it 219 z))).
 { eapply transitive;[eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,depth|apply ArithmeticExponentLaws.lower]|apply(ArithmeticTermTowerBounds.height_monotone 1 219);lia]. }
 pose(parts:=Payload.input_parts G a b A B);pose(parts':=Payload.input_parts G c d C D).
 pose(send:=fun k t y (dn:derives G(Le k(it 1 z)))(fee:derives G(Le t z))(row:derives G(erases(p 0)(p 1)k t y))=>
 erasure G _ _ _ _ _ _ _ _ _ _ _ _ (original _ _ h)(source _ _ h)raw six raw_room six_room dn fee row).
 pose(d0:=transitive _ _ _ _ depth(ArithmeticTermTowerBounds.increasing 1 G z)).
 pose(d1:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ depth)(ArithmeticExponentLaws.lower G z)).
 apply(Packet.pack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 (send _ _ _ d0(transitive _ _ _ _ (fst parts)lp)(domain_row _ _ _ _ _ _ _ _ _ _ _ _ l))
 (send _ _ _ d0(transitive _ _ _ _ (fst parts')rp)(domain_row _ _ _ _ _ _ _ _ _ _ _ _ r))
 (send _ _ _ d1(transitive _ _ _ _ (snd parts)lp)(codomain_row _ _ _ _ _ _ _ _ _ _ _ _ l))
 (send _ _ _ d1(transitive _ _ _ _ (snd parts')rp)(codomain_row _ _ _ _ _ _ _ _ _ _ _ _ r))).
 - exact(Receiver.recycle _ _ _ _ _ _ _ _ _ _ _ _ z 219 (large _ _ h)(final _ _ h)raw six raw_room six_room dl dom).
 - exact(Receiver.recycle _ _ _ _ _ _ _ _ _ _ _ _ z 219 (opening_raw _ _ _ o)(output _ _ _ o)raw six raw_room six_room cl cod).
Qed.
End Fields.
Theorem fields G p q n a b c d A B C D L U e z T R V H
 (h:supply G p)(o:opening G p q)(raw:derives G(model T R(Succ T)))(six:derives G(TypingProgram.model V R(Succ T)H))
 (raw_room:derives G(Le(it 374 z)T))(six_room:derives G(Le(it 36 T)V))
 (depth:derives G(Le n z))(ec:derives G(Le e z))(lp:derives G(Le(prod a b A B)z))(rp:derives G(Le(prod c d C D)z))
 (lo:derives G(erases(p 0)(p 1)n(prod a b A B)L))(hi:derives G(erases(p 0)(p 1)n(prod c d C D)U))
 (tree:derives G(signed(p 0)(p 1)n e L U)):
 derives G(Packet.fields V H V H(it 219 z)n A B C D).
Proof.
 eapply(open_signed_products _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (source _ _ h)lo hi tree).
 intros J f mv K g mg v w t l r mid.
 rewrite !Packet.fields_ren,!ArithmeticTermTowerBounds.iterate_rename.
 pose(h':=move _ _ _ _ mg(move _ _ _ _ mv h));pose(o':=move_opening _ _ _ _ _ mg(move_opening _ _ _ _ _ mv o)).
 refine(opened K (acted g(acted f p))(acted g(acted f q))(t n)(t a)(t b)(t c)(t d)(t A)(t B)(t C)(t D)(t L)(t U)(t e)(t z)(t T)(t R)(t V)(t H) h' o' _ _ _ _ _ _ _ _ _ _ v w l r mid).
 Local Ltac twice mv mg h:=
  let x:=fresh in let y:=fresh in pose proof(mv _ h)as x;
  rewrite ?model_rename,?model_ren,?erases_ren in x;cbn [rename_formula] in x;rewrite ?product_ren,?ArithmeticTermTowerBounds.iterate_rename in x;
  pose proof(mg _ x)as y;rewrite ?model_rename,?model_ren,?erases_ren in y;cbn [rename_formula] in y;rewrite ?product_ren,?ArithmeticTermTowerBounds.iterate_rename in y;exact y.
 - twice mv mg raw.
 - twice mv mg six.
 - twice mv mg raw_room.
 - twice mv mg six_room.
 - twice mv mg depth.
 - twice mv mg ec.
 - twice mv mg lp.
 - twice mv mg rp.
 - twice mv mg lo.
 - twice mv mg hi.
Qed.
Print Assumptions fields.
