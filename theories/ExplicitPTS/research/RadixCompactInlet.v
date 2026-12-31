From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactEntryFields RadixCompactVerdictGround RadixCompactCommon RadixCompactBanks.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma closed_owned {S A:Set} p a cap(t:term S A):RadixPositiveErase.owned p a cap t=true->names t=[].
Proof. induction t using terms;[discriminate|cbn[RadixPositiveErase.owned names];rewrite !andb_true_iff;intros[[[_ _] _] All];induction H;[reflexivity|cbn[forallb]in All;apply andb_true_iff in All as[O R];cbn[flat_map];now rewrite(H O),(IHForall R)]]. Qed.
Section Inlet.
Variable b:nat.
Local Abbreviation T:=(RadixCompactRelease.label b).
Local Abbreviation old:=(@RadixCompactRelease.Old b).
Local Abbreviation front:=(@RadixCompactWidthHost.front b).
Local Abbreviation mat:=(fun x=>RadixCompactCommon.parent b(RadixCompactCommon.Memory x)).
Definition ordinary s:=old(front(RadixRAMTreeWidth.Old s)).
Definition heap t:=rename mat(@RadixRAMTrie.store unit t).
Local Abbreviation sub q lib m rs rr bank:=(RadixCompactVerdictGround.socket b q lib m rs rr bank).
Lemma ordinary_sign x:RadixCompactRelease.pos(ordinary x)=RadixOrdinaryRawHost.pos x.
Proof. apply RadixCompactWidthHost.front_pos. Qed.
Lemma ordinary_degree x:RadixCompactRelease.aux(ordinary x)=RadixOrdinaryRawHost.aux x.
Proof. apply(@RadixPortUnion.installed_aux _ _ (@RadixCompactWidthHost.supply b) _ _
 (@RadixPoolOverlay.ar _ b RadixRAMTreeWidth.pool RadixCompactWidthHost.view RadixRAMTreeWidth.pos RadixRAMTreeWidth.aux RadixCompactWidthHost.known(fun _=>eq_refl))). Qed.
Lemma ordinary_cell s:RadixRAMTrie.pos s=true->
 ordinary(RadixOrdinaryRawHost.before(RadixOrdinaryRawHost.to_left(RadixOrdinaryRawHost.M s)))=mat s.
Proof. intro P;apply(f_equal old);apply RadixCompactWidthHost.common,P. Qed.
Lemma synthetic t:rename ordinary(@RadixOrdinaryRawBackend.right unit(RadixOrdinaryRawRun.raw_db t))=heap t.
Proof. unfold RadixOrdinaryRawBackend.right,RadixOrdinaryRawRun.raw_db,RadixRAMBuild.store,heap;rewrite !rename_twice;apply RadixCompactEntryFields.store_agrees;intros s P;apply ordinary_cell,P. Qed.
Lemma database t:rename ordinary(@RadixOrdinaryRawBackend.left unit(RadixOrdinaryIndex.db t))=heap t.
Proof. unfold RadixOrdinaryRawBackend.left,RadixOrdinaryIndex.db,RadixPositionScan.store,heap;rewrite !rename_twice;apply RadixCompactEntryFields.store_agrees;intros s P;apply ordinary_cell,P. Qed.
Local Abbreviation src q lib m rs rr bank:=(RadixParkSource.source(RadixParkSource.data b q lib m rs rr bank)).
Lemma origins q lib m rs rr bank:let k:=3+NetBits.width(S b)q in sub q lib m rs rr bank 1=heap(RadixPositionTable.origin_db k lib).
Proof. intro k;change(@RadixCompactVerdictGround.hold b(RadixParkOpen.origin_db(src q lib m rs rr bank))=heap(RadixPositionTable.origin_db k lib)).
 rewrite RadixCompactStores.origins;unfold RadixCompactStores.store;apply RadixCompactVerdictGround.kept,RadixGroundPorts.trie. Qed.
Lemma positions q lib m rs rr bank:let f:=5+NetBits.width(S b)q in sub q lib m rs rr bank 2=heap(RadixPositionTable.position_db f rs(RadixJointBounds.forest lib)).
Proof. intro f;change(@RadixCompactVerdictGround.hold b(RadixParkOpen.position_db(src q lib m rs rr bank))=heap(RadixPositionTable.position_db f rs(RadixJointBounds.forest lib))).
 rewrite RadixCompactStores.positions;unfold RadixCompactStores.store;apply RadixCompactVerdictGround.kept,RadixGroundPorts.trie. Qed.
Lemma pool q lib m rs rr bank:let k:=3+NetBits.width(S b)q in sub q lib m rs rr bank 3=heap(RadixPoolDirectory.store_for k lib).
Proof. intro k;change(@RadixCompactVerdictGround.hold b(RadixParkOpen.pool(src q lib m rs rr bank))=heap(RadixPoolDirectory.store_for k lib)).
 rewrite RadixCompactStores.pool;unfold RadixCompactStores.store;apply RadixCompactVerdictGround.kept,RadixGroundPorts.trie. Qed.
Lemma mark q lib m rs rr bank:let t:=sub q lib m rs rr bank 0 in agents t=1 /\ RadixPositiveErase.owned(@RadixCompactRelease.pos b)(@RadixCompactRelease.aux b)10 t=true.
Proof. split;reflexivity. Qed.
Local Abbreviation rbank:=RadixCompactEntryFields.bank.
Local Abbreviation l:=RadixCompactEntryFields.l.
Local Abbreviation r:=RadixCompactEntryFields.r.
Local Abbreviation scr:=RadixCompactEntryFields.scraps.
Definition liftfield(t:term RadixOrdinaryRawHost.label unit):=rename ordinary t.
Definition source h:=old(@RadixCompactWidth.left b(RadixBackendRelocate.hd h)).
Definition bits t:=@datum T source unit(fun _=>node(source NetWords.E)[])t.
Definition wrap(o:term(RadixCompactWidthHost.label b)unit)(t:term RadixOrdinaryRawHost.label unit):=
 rename old(sub_term(fun _:unit=>o)(rename(fun x=>front(RadixRAMTreeWidth.Old x))t)).
Lemma wrapped o t:names t=[]->wrap o t=liftfield t.
Proof. intro G;unfold wrap,liftfield;rewrite RadixGroundPorts.inert by exact G;now rewrite rename_twice. Qed.
Lemma lifted o t:RadixPositiveErase.owned RadixOrdinaryRawHost.pos RadixOrdinaryRawHost.aux 10 t=true->wrap o t=liftfield t.
Proof. intro O;apply wrapped;exact(@closed_owned _ _ _ _ 10 _ O). Qed.
Lemma word_bank o t:wrap o(rename RadixOrdinaryRawHost.before(rename RadixOrdinaryFinalHost.Prep(RadixRAMTreeNames.input_bank t)))=bits t.
Proof. unfold wrap,bits,RadixRAMTreeNames.input_bank,RadixBackendRelocate.source;rewrite !rename_twice;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma raw_heap o d:wrap o(@RadixOrdinaryRawBackend.right unit(RadixOrdinaryRawRun.raw_db d))=heap d.
Proof. rewrite wrapped;[apply synthetic|unfold RadixOrdinaryRawBackend.right,RadixOrdinaryRawRun.raw_db,RadixRAMBuild.store;rewrite !free_port;apply RadixGroundPorts.trie]. Qed.
Lemma other_heap o d:wrap o(@RadixOrdinaryRawBackend.left unit(RadixOrdinaryIndex.db d))=heap d.
Proof. rewrite wrapped;[apply database|unfold RadixOrdinaryRawBackend.left,RadixOrdinaryIndex.db,RadixPositionScan.store;rewrite !free_port;apply RadixGroundPorts.trie]. Qed.
Lemma attached q lib a t m rs rr db next m0 rs0 rr0:let k:=3+NetBits.width(S b)q in let f:=2+k in
 let g:=rbank k a lib t m rs rr db next in let o:=RadixCompactBanks.socket b q lib m0 rs0 rr0 t in
 let socket:=sub q lib m0 rs0 rr0 t in let dir:=RadixOrdinaryDirectory.database k a lib in
 let tree:=RadixPositionTable.position_db f rs(RadixOrdinaryNames.trees lib a)in
 place old(@RadixCompactWidth.result b unit k a lib t m rs rr db next o)=
 equation(node(old(@RadixCompactWidthHost.ready b))[liftfield(l g 0);liftfield(l g 1);bits t])
 (node(ordinary RadixOrdinaryRawHost.Context)[heap db;heap dir;heap tree;liftfield(r g 3);liftfield(r g 4);
 node(old(@RadixCompactWidthHost.next b))(map socket(seq 0 7))]).
Proof. intros k f g o socket dir tree;pose proof(@RadixCompactEntryFields.leaves k a lib t m rs rr db next)as All;fold g in All;
 change(forallb (RadixPositiveErase.owned RadixOrdinaryRawHost.pos RadixOrdinaryRawHost.aux 10)[l g 0;l g 1;r g 3;r g 4]=true)in All;cbn[forallb]in All;rewrite !andb_true_iff in All;destruct All as[A0[B0[C0[D0 _]]]].
 unfold RadixCompactWidth.result,graft;rewrite place_twice.
 let rhs:=match goal with |- _ = ?rhs => constr:(rhs) end in change(equation(node(old(@RadixCompactWidthHost.ready b))[wrap o(l g 0);wrap o(l g 1);wrap o(rename RadixOrdinaryRawHost.before(rename RadixOrdinaryFinalHost.Prep(RadixRAMTreeNames.input_bank t)))])
 (node(ordinary RadixOrdinaryRawHost.Context)[wrap o(RadixOrdinaryRawBackend.right(RadixOrdinaryRawRun.raw_db db));wrap o(RadixOrdinaryRawBackend.left(RadixOrdinaryIndex.db dir));wrap o(RadixOrdinaryRawBackend.left(RadixOrdinaryIndex.db tree));wrap o(r g 3);wrap o(r g 4);rename old o])=rhs).
 rewrite (@lifted o _ A0),(@lifted o _ B0),(@lifted o _ C0),(@lifted o _ D0),word_bank,raw_heap,!other_heap;reflexivity. Qed.
End Inlet.
Print Assumptions synthetic.
Print Assumptions pool.
