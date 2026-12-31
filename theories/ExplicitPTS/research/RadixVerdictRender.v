From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixOccurrenceGroups RadixReplyTraversal RadixVerdictWire RadixVerdictRows RadixVerdictNumbers RadixVerdictPack RadixVerdictJoin.
From PTSrk.ExplicitPTS.research Require RadixLevelHost RadixLoadRules RadixScatterNext RadixReplyPorts RadixReplyValues RadixPorts RadixVerdictPorts RadixVerdictHost RadixGatherPairHost RadixVerdictRoots RadixVerdictBank RadixCatalogVerdict RadixCatalogRelease RadixScatterNextInputs RadixCatalogRun RadixCatalogCost.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module W:=RadixVerdictWire. Module H:=RadixLevelHost. Module Z:=RadixVerdictJoin. Module VP:=RadixVerdictPorts. Module VH:=RadixVerdictHost. Module CR:=RadixCatalogRelease.
Definition native_data d:=match d with
 |W.End=>Some(H.sort RadixPorts.EndKey)|W.Bit b=>Some(H.sort(RadixPorts.Digit b))
 |W.Branch=>Some(H.sort RadixPorts.Branch)|W.Single=>Some(H.sort RadixPorts.Single)
 |W.QLeaf=>Some(H.Next RadixScatterNext.QLeaf)|W.QFork=>Some(H.Next RadixScatterNext.QFork)
 |W.Cend=>Some(H.Lookup RadixReplyPorts.End)|W.Address=>Some(H.Lookup(RadixReplyPorts.Op RadixReplyMachine.Address))
 |W.Datum=>Some(H.Lookup(RadixReplyPorts.Op RadixReplyMachine.Datum))|W.Check=>Some(H.Load RadixLoadRules.Check)|W.Finish=>Some(H.Load RadixLoadRules.FinishBank)|_=>None end.
Section Renderer.
Context {T:Set}(i:W.symbol->T)(k:H.symbol->T).
Hypothesis tags:forall d s,native_data d=Some s->i(W.D d)=k s.
Section Values.
Context {X Y:Set}(f:X->term T Y).
Definition im(t:term W.symbol X):=sub_term f(rename i t).
Lemma object (d:W.dat) s ts:native_data d=Some s->im(W.d d ts)=node(k s)(map im ts).
Proof. intro E;unfold im,W.d;cbn [rename sub_term];rewrite map_map,(@tags _ _ E);reflexivity. Qed.
Ltac paint:=match goal with |-context[im(W.d ?tag ?ts)]=>let z:=eval cbv [native_data] in (native_data tag) in lazymatch z with Some ?sym=>rewrite(@object tag sym ts eq_refl)end end.
Lemma sortword bs:im(W.word bs)=rename k(rename H.sort(RadixPorts.bits bs)).
Proof. induction bs;[apply (@object W.End (H.sort RadixPorts.EndKey)[] eq_refl)|];change(im(W.d(W.Bit a)[W.word bs])=node(k(H.sort(RadixPorts.Digit a)))[rename k(rename H.sort(RadixPorts.bits bs))]);paint;cbn[map];now rewrite IHbs. Qed.
Lemma ask_key bs:im(W.word bs)=rename k(rename H.next(material(RadixScatterNext.rank_word bs))).
Proof. induction bs;[apply (@object W.End (H.sort RadixPorts.EndKey)[] eq_refl)|];change(im(W.d(W.Bit a)[W.word bs])=node(k(H.sort(RadixPorts.Digit a)))[rename k(rename H.next(material(RadixScatterNext.rank_word bs)))]);paint;cbn[map];now rewrite IHbs. Qed.
Lemma ask_home bs:im(W.word bs)=rename k(rename H.next(material(RadixScatterNext.sort_word bs))).
Proof. induction bs;[apply (@object W.End (H.sort RadixPorts.EndKey)[] eq_refl)|];change(im(W.d(W.Bit a)[W.word bs])=node(k(H.sort(RadixPorts.Digit a)))[rename k(rename H.next(material(RadixScatterNext.sort_word bs)))]);paint;cbn[map];now rewrite IHbs. Qed.
Lemma query_image q:im(tree W.Query(rmap Z.qrow q))=rename k(CR.query_bank q).
Proof. induction q as[[a b]|l IH r IR].
 - change(im(W.d W.QLeaf[W.word a;W.word b])=node(k(H.Next RadixScatterNext.QLeaf))[rename k(rename H.next(material(RadixScatterNext.rank_word a)));rename k(rename H.next(material(RadixScatterNext.sort_word b)))]);paint;cbn [map];now rewrite ask_key,ask_home.
 - change(im(W.d W.QFork[tree W.Query(rmap Z.qrow l);tree W.Query(rmap Z.qrow r)])=node(k(H.Next RadixScatterNext.QFork))[rename k(CR.query_bank l);rename k(CR.query_bank r)]);paint;cbn [map];now rewrite IH,IR. Qed.
Lemma test_word bs:im(W.word bs)=rename k(VH.obj(VP.word bs)).
Proof. induction bs;[apply (@object W.End (H.sort RadixPorts.EndKey)[] eq_refl)|];change(im(W.d(W.Bit a)[W.word bs])=node(k(H.sort(RadixPorts.Digit a)))[rename k(VH.obj(VP.word bs))]);paint;cbn[map];now rewrite IHbs. Qed.
Lemma lane_image bs:im(W.lane(W.word bs))=rename k(VH.obj(VP.row(true::bs))).
Proof. change(im(W.d W.Single[W.word [];W.word(true::bs)])=node(k(H.sort RadixPorts.Single))[rename k(VH.obj(VP.word []));rename k(VH.obj(VP.word(true::bs)))]);paint;cbn [map];now rewrite !test_word. Qed.
Lemma pair_words rw(l r:W.endpoint):RadixVerdict.words(RadixVerdictRoots.extent_test rw(Z.pair_roots(l,r)))=
 (true::digits rw(extent l),true::digits rw(extent r)).
Proof. apply RadixVerdict.words_encode;now rewrite !digits_length. Qed.
Lemma length_image rw t:im(tree W.Length(rmap(lenpair rw)t))=rename k(VH.obj(VP.bank(rmap(RadixVerdictRoots.extent_test rw)(rmap Z.pair_roots t)))).
Proof. induction t as[[l r]|l IH r IR].
 - cbn [VP.bank rmap];rewrite pair_words;change(im(W.d W.Branch[W.lane(W.word(digits rw(extent l)));W.lane(W.word(digits rw(extent r)))])=
  node(k(H.sort RadixPorts.Branch))[rename k(VH.obj(VP.row(true::digits rw(extent l))));rename k(VH.obj(VP.row(true::digits rw(extent r))))]);paint;cbn [map];now rewrite !lane_image.
 - change(im(W.d W.Branch[tree W.Length(rmap(lenpair rw)l);tree W.Length(rmap(lenpair rw)r)])=node(k(H.sort RadixPorts.Branch))[rename k(VH.obj(VP.bank(rmap(RadixVerdictRoots.extent_test rw)(rmap Z.pair_roots l))));rename k(VH.obj(VP.bank(rmap(RadixVerdictRoots.extent_test rw)(rmap Z.pair_roots r))))]);paint;cbn[map];now rewrite IH,IR. Qed.
Lemma timer n:im(clock n)=rename k(rename H.sort(RadixPorts.counter n)).
Proof. induction n;[apply (@object W.End (H.sort RadixPorts.EndKey)[] eq_refl)|];change(im(W.d(W.Bit false)[clock n])=node(k(H.sort(RadixPorts.Digit false)))[rename k(rename H.sort(RadixPorts.counter n))]);paint;cbn[map];now rewrite IHn. Qed.
Local Abbreviation ops :=(fun ps=>@RadixGatherPairHost.obj H.symbol H.gather Y (RadixReplyController.commands ps)).
Lemma data_ops n:im(cmds W.Datum n(W.d W.Cend[]))=rename k(ops(repeat RadixReplyMachine.Datum n)).
Proof. induction n;[apply(@object W.Cend (H.Lookup RadixReplyPorts.End)[] eq_refl)|];change(im(W.d W.Datum[cmds W.Datum n(W.d W.Cend[])])=node(k(H.Lookup(RadixReplyPorts.Op RadixReplyMachine.Datum)))[rename k(ops(repeat RadixReplyMachine.Datum n))]);paint;cbn[map];now rewrite IHn. Qed.
Lemma address_ops n rw:im(cmds W.Address n(cmds W.Datum rw(W.d W.Cend[])))=rename k(ops(repeat RadixReplyMachine.Address n++repeat RadixReplyMachine.Datum rw)).
Proof. induction n;[apply data_ops|];change(im(W.d W.Address[cmds W.Address n(cmds W.Datum rw(W.d W.Cend[]))])=node(k(H.Lookup(RadixReplyPorts.Op RadixReplyMachine.Address)))[rename k(ops(repeat RadixReplyMachine.Address n++repeat RadixReplyMachine.Datum rw))]);paint;cbn[map];now rewrite IHn. Qed.
Theorem body coord rw h qt parents x(o:term H.symbol Y):f x=rename k o->
 im(verdict coord rw h(tree W.Query(rmap Z.qrow qt))(tree W.Length(rmap(lenpair rw)parents))(var x))=
 rename k(CR.check qt(RadixVerdictBank.finish(RadixLevelGather.aw coord)rw h(rmap(RadixVerdictRoots.extent_test rw)(rmap Z.pair_roots parents))o)).
Proof. intro E;unfold verdict;paint;cbn[map];paint;cbn[map];rewrite !timer,address_ops,length_image,query_image;change(im(var x))with(f x);now rewrite E. Qed.
End Values.
End Renderer.
Print Assumptions body.
