From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeActions RadixRAMTreeHost RadixRAMTreeJobUnion RadixRAMTreeUnion RadixRAMTreeBridge RadixRAMTreeSaved RadixRAMTreeAssets RadixRAMTreeRecode RadixRAMTreeEntry RadixRAMTreeReclaim RadixRAMTreeLoop RadixRAMTreeSerial RadixRAMTreeWidth RadixRAMTreeNames RadixOrdinaryRawBackend RadixOrdinaryRawHost RadixOrdinaryIndex RadixOrdinaryBackend RadixOrdinaryHost RadixOrdinaryFinalHost RadixOrdinaryRawRun RadixOrdinaryRawPorts RadixOrdinaryJobHost RadixOrdinaryPiSteps RadixBackendRelocate RadixRAMTrie RadixPoolMerge RadixPositiveErase RadixStoreErase RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition hol s:=RadixRAMTreeHost.read(RadixRAMTreeSerial.Core(RadixRAMTreeWidth.Old s)).
Definition heap {X:Set} m:=rename RadixRAMTreeHost.queue(@RadixRAMTreeReclaim.store X m).
Definition old_mem s:=hol(RadixOrdinaryRawHost.before(RadixOrdinaryRawHost.to_left(RadixOrdinaryRawHost.M s))).
Lemma raw_mem s:old_mem s=RadixRAMTreeHost.queue(RadixRAMTreeReclaim.trie s).
Proof. change(RadixRAMTreeHost.old(RadixRAMTreeJobUnion.after(RadixRAMTreeUnion.left(RadixRAMTreeUnion.a s)))=RadixRAMTreeHost.old(RadixRAMTreeJobUnion.after(RadixRAMTreeUnion.right(RadixRAMTreeUnion.b s))));unfold RadixRAMTreeUnion.right,RadixPoolMerge.joinr;now rewrite RadixRAMTreeUnion.rb. Qed.
Lemma cache_mem s:RadixRAMTreeHost.queue(RadixRAMTreeReclaim.trie s)=RadixRAMTreeHost.ordinary(RadixOrdinaryJobHost.native_mem s).
Proof. change(RadixRAMTreeHost.old(RadixRAMTreeJobUnion.after(RadixRAMTreeUnion.right(RadixRAMTreeUnion.b s)))=RadixRAMTreeHost.old(RadixRAMTreeJobUnion.before(RadixRAMTreeJobUnion.primary(RadixRAMTreeJobUnion.Mem s))));rewrite <-RadixRAMTreeJobUnion.mem_secondary;unfold RadixRAMTreeJobUnion.after,RadixPoolMerge.joinr;now rewrite RadixRAMTreeJobUnion.sref. Qed.
Lemma cache_ord k:RadixRAMTreeHost.queue(RadixRAMTreeReclaim.lift(RadixRAMTreeLoop.ord k))=RadixRAMTreeHost.ordinary(RadixOrdinaryJobHost.Ord k).
Proof. change(RadixRAMTreeHost.old(RadixRAMTreeJobUnion.after(RadixRAMTreeJobUnion.secondary(RadixRAMTreeJobUnion.Job k)))=RadixRAMTreeHost.old(RadixRAMTreeJobUnion.before(RadixRAMTreeJobUnion.primary(RadixRAMTreeJobUnion.Job k))));unfold RadixRAMTreeJobUnion.after,RadixPoolMerge.joinr;now rewrite RadixRAMTreeJobUnion.sref. Qed.
Lemma synthetic {X:Set}s:rename hol(@RadixOrdinaryRawBackend.right X(RadixOrdinaryRawRun.raw_db s))=heap s.
Proof. unfold RadixOrdinaryRawBackend.right,RadixOrdinaryRawRun.raw_db,RadixRAMBuild.store,heap;rewrite RadixRAMTreeReclaim.store_view,!rename_twice;apply RadixRAMTreeActions.rename_ext;intro k;apply raw_mem. Qed.
Lemma database {X:Set}s:rename hol(@RadixOrdinaryRawBackend.left X(RadixOrdinaryIndex.db s))=heap s.
Proof. unfold RadixOrdinaryRawBackend.left,RadixOrdinaryIndex.db,RadixPositionScan.store,heap;rewrite RadixRAMTreeReclaim.store_view,!rename_twice;apply RadixRAMTreeActions.rename_ext;intro k;apply raw_mem. Qed.
Definition saved_bank t:=rename hol(rename RadixRAMTreeSaved.bring(RadixRAMTreeNames.input_bank t)).
Lemma old_bank t:saved_bank t=@RadixRAMTreeBridge.wordtree _ RadixRAMTreeHost.data RadixRAMTreeHost.gate unit t true.
Proof. unfold saved_bank,RadixRAMTreeNames.input_bank,RadixBackendRelocate.source,RadixRAMTreeBridge.wordtree;induction t;cbn [datum rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma new_bank {X:Set}t:@RadixRAMTreeBridge.wordtree _ RadixRAMTreeHost.data RadixRAMTreeHost.gate X t false=rename RadixRAMTreeHost.queue(@RadixRAMTreeEntry.bits X t).
Proof. unfold RadixRAMTreeEntry.bits,RadixRAMTreeBridge.wordtree;induction t;cbn[datum rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma positive x:RadixPositiveErase.owned RadixOrdinaryRawHost.pos RadixOrdinaryRawHost.aux 10 x=true->RadixPositiveErase.owned RadixRAMTreeHost.pos RadixRAMTreeHost.aux 10(rename hol(x:term RadixOrdinaryRawHost.label unit))=true.
Proof. eapply(@RadixStoreErase.lift _ _ _ hol RadixOrdinaryRawHost.pos RadixRAMTreeHost.pos RadixOrdinaryRawHost.aux RadixRAMTreeHost.aux 10);[intro k;unfold hol;now rewrite RadixRAMTreeHost.input_pol|intro k;unfold hol;now rewrite RadixRAMTreeHost.input_aux]. Qed.
Definition source k n t x f m rows rr db next:=place hol(RadixOrdinaryRawBackend.result k true x f m rows rr(RadixRAMTreeNames.marks n)(RadixRAMTreeNames.input_bank t)(var tt)db next).
Definition state t db orig slots:=RadixRAMTreeBridge.run RadixRAMTreeHost.gate(rename RadixRAMTreeHost.queue(@RadixRAMTreeEntry.bits unit t))(heap db)(heap orig)(heap slots)(var tt).
Definition syntax x:=rename hol(rename RadixRAMTreeSaved.bring(@RadixOrdinarySteps.src unit x)).
Definition ticks n:=rename hol(rename RadixRAMTreeSaved.bring(RadixRAMTreeNames.marks n)).
Definition count k x:=rename hol(@RadixOrdinaryRawBackend.left unit(RadixOrdinaryBackend.num k(RadixOrdinaryForest.count x))).
Definition archive k n t x f m rows rr next:=let field:=S(S k)in let ts:=RadixOrdinaryNames.trees f x in rename hol(RadixRAMTreeAssets.retained k true x f m rr(RadixPositionTable.rows field rows ts)(RadixOrdinaryDirectory.links x f)(RadixRAMTreeNames.marks n)(RadixRAMTreeNames.input_bank t)(var tt)next(RadixOrdinaryBackend.sizes field ts)(RadixOrdinaryForest.count x)(RadixArgumentLayout.total(RadixOrdinaryBudget.roots f x))).
Lemma released k n t x f m rows rr db next:source k n t x f m rows rr db next=
 RadixRAMTreeBridge.inlet RadixRAMTreeHost.ready RadixRAMTreeHost.ctx(syntax x)(ticks n)(saved_bank t)(heap db)(heap(RadixOrdinaryDirectory.database k x f))(heap(RadixPositionTable.position_db(S(S k))rows(RadixOrdinaryNames.trees f x)))(archive k n t x f m rows rr next)(count k x)(var tt).
Proof. unfold source,RadixOrdinaryRawBackend.result;cbn beta zeta;unfold RadixRAMTreeBridge.inlet;cbn[place rename map];rewrite synthetic,!database;unfold syntax,ticks,saved_bank,archive,RadixRAMTreeAssets.retained,count,RadixOrdinaryRawBackend.left,RadixRAMTreeSaved.bring;cbn[rename map];rewrite !rename_twice;reflexivity. Qed.
Lemma disposal_weight u v g count bank synth ids sites:
 u+(v+(g+(count+0)))<=1+(u+(v+(bank+0)))+(1+(synth+(ids+(sites+(g+(count+(0+0))))))).
Proof. lia. Qed.
Theorem handoff c w ws t n x f m rows rr db next:let q:=length ws in let h:=Nat.log2_up q in let k:=S(S(S w))in let orig:=RadixOrdinaryDirectory.database k x f in let slots:=RadixPositionTable.position_db(S(S k))rows(RadixOrdinaryNames.trees f x)in
 Forall(fun x:list bool=>length x=w)ws->regular h t->NetWords.words t=map NetBits.stream ws++repeat Blank(2^h-q)->
 exists d,RadixBackendWire.path RadixRAMTreeHost.pos(RadixRAMTreeHost.table c)(source k n t x f m rows rr db next)d d(state t db orig slots) /\ d<=25*(q+1)*(w+1)+2*size(source k n t x f m rows rr db next)+3.
Proof. intros q h k orig slots Width Rg Rows;set(g:=archive k n t x f m rows rr next);assert(Safe:forallb(RadixPositiveErase.owned RadixRAMTreeHost.pos RadixRAMTreeHost.aux 10)[syntax x;ticks n;g;count k x]=true).
 { cbn [forallb];rewrite !andb_true_iff;repeat first[split|reflexivity|apply positive;first[apply RadixRAMTreeSaved.syntax|apply RadixRAMTreeSaved.marks|apply RadixRAMTreeAssets.archive|apply RadixRAMTreeSaved.count]]. }
 destruct(@RadixRAMTreeBridge.live_bank _ RadixRAMTreeJobUnion.pos RadixRAMTreeJobUnion.aux(RadixRAMTreeJobUnion.table c)RadixRAMTreeHost.data RadixRAMTreeHost.view RadixRAMTreeHost.ready RadixRAMTreeHost.ctx RadixRAMTreeHost.isr RadixRAMTreeHost.isc RadixRAMTreeHost.gate RadixRAMTreeHost.data_ref RadixRAMTreeHost.data_pos RadixRAMTreeHost.gate_pos eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl(RadixRAMTreeHost.free c)unit w ws t(syntax x)(ticks n)(heap db)(heap orig)(heap slots)g(count k x)(var tt)Width Rg Rows Safe)as[d[P Bound]];exists d;split.
 - rewrite released,old_bank;unfold state;rewrite new_bank in P;exact P.
 - rewrite released;fold g;cbn[RadixRAMTreeBridge.inlet size agents fold_right map]in Bound|-*;fold q in Bound. eapply Nat.le_trans;[exact Bound|apply Nat.add_le_mono_r,Nat.add_le_mono_l,Nat.mul_le_mono_l]. apply disposal_weight. Qed.
Print Assumptions handoff.
