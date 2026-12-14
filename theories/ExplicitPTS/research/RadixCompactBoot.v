From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordCodec Serial.
From PTSrk.ExplicitPTS.research Require RadixCompactOpenRun RadixCompactAssets RadixCompactInstalledBanks.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma grafts {L S T A B C:Set}(j:S->T)(i:L->S)(v:B->term T C)(u:A->term S B)(g:graph L A):
 graft j v(graft i u g)=graft(fun s=>j(i s))(fun a=>sub_term v(rename j(u a)))g.
Proof. unfold graft;now rewrite plugging,place_twice,graph_comp. Qed.
Section Boot.
Variable b:nat.
Local Abbreviation T:=(@RadixCompactMachine.label b).
Local Abbreviation old:=(@RadixCompactMachine.back b).
Local Abbreviation right:=(@RadixCompactMachine.jobs b).
Local Abbreviation stage:=RadixCompactHost.stage.
Local Abbreviation store:=(@RadixCompactHostWords.store unit).
Local Abbreviation tree:=RadixCompactHost.tree.
Local Abbreviation bi:=(@RadixCompactMachine.width b).
Local Abbreviation p:=(@RadixCompactMachine.pos b).
Local Abbreviation tab:=(@RadixCompactMachine.table b).
Definition queue_port q lib a db r0 rs:=let k:=3+NetBits.width(S b)q in let f:=2+k in
 let ord:=node(tree(RadixRAMTreeLoop.New RadixRAMTreeLoop.Ordinary))[store db;store(RadixOrdinaryDirectory.database k a lib);store(RadixPositionTable.position_db f rs(RadixOrdinaryNames.trees lib a))]in
 RadixCompactAssets.socket ord(store(RadixPoolDirectory.store_for k lib))(store(RadixPositionTable.origin_db k lib))(store(RadixPositionTable.position_db f r0(RadixJointBounds.forest lib)))(RadixCompactHostWords.word[])(var tt).
Lemma ground_store(o:term T unit)d:
 sub_term(fun _:unit=>o)(rename right(store d))=@RadixCompactOpenRun.heap b d.
Proof. rewrite RadixGroundPorts.inert by (unfold RadixCompactHostWords.store;rewrite free_port;apply RadixGroundPorts.trie);symmetry;apply RadixCompactOpenRun.physical_store. Qed.
Definition mounted q lib a t m r0 rr db rs (g:graph RadixRAMRequests.label unit):=
 graft right(fun _:unit=>@RadixCompactOpenRun.boundary b q lib m r0 rr t)
 (graft RadixCompactAssets.req(fun _:unit=>queue_port q lib a db r0 rs)g).
Lemma socket q lib a t m r0 rr db rs g:mounted q lib a t m r0 rr db rs g=
 graft(@RadixCompactIntake.embed b)(fun _:unit=>@RadixCompactOpenRun.socket b q lib a t m r0 rr db rs)g.
Proof. unfold mounted;rewrite grafts;apply graph_ext;intros [];unfold queue_port,RadixCompactOpenRun.socket,RadixCompactAssets.socket;cbv zeta;cbn [rename sub_term map];rewrite !ground_store;reflexivity. Qed.
Theorem ready ws lib a t m rs rr db next m0 rs0 rr0:let q:=length ws in let w:=NetBits.width(S b)q in let k:=3+w in
 let out:=RadixCompactBanks.socket b q lib m0 rs0 rr0 t in
 Forall(fun x:list bool=>length x=w)ws->regular(Nat.log2_up q)t->NetWords.words t=map NetBits.stream ws++repeat Blank(2^Nat.log2_up q-q)->
 exists g d,RadixBackendWire.path p tab(place bi(@RadixCompactWidth.result b unit k a lib t m rs rr db next out))d d(mounted q lib a t m0 rs0 rr0 db rs g) /\
 RadixCompactIntake.measured w ws t g /\d<=2125*(q+1)*(w+1)+2*size(RadixCompactEntryFields.bank k a lib t m rs rr db next)+6.
Proof. intros q w k out W R Cells;destruct(@RadixCompactOpenRun.prepared b ws lib a t m rs rr db next m0 rs0 rr0 W R Cells)as[i[Pass PC]].
 destruct(@RadixCompactIntake.run b unit w ws t(@RadixCompactOpenRun.socket b q lib a t m0 rs0 rr0 db rs)(@RadixMasterRaw.width_fits b q) W R Cells)as[g[d[Use[Info Cost]]]];
 exists g,(i+d);split;[rewrite socket;eapply RadixBackendWire.link;[exact Pass|exact Use]|split;[exact Info|fold q w k in PC,Cost;nia]]. Qed.
End Boot.
Print Assumptions ready.
