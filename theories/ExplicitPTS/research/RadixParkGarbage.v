From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixMasterErase RadixStoreErase RadixPositionFlow RadixSliceFlow RadixPoolRaw RadixIndexBoot.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation clean:=RadixPositiveErase.owned.
Lemma child {T A:Set}(p:T->bool)(a:T->nat)n node_ (xs:list(term T A)) t:clean p a n(node node_ xs)=true->In t xs->clean p a n t=true.
Proof. cbn[RadixPositiveErase.owned];rewrite !andb_true_iff,forallb_forall;firstorder. Qed.
Lemma position_word {A:Set} k bs:clean RadixPositionPorts.pos RadixPositionPorts.aux 4(@RadixPositionScan.word A k bs)=true.
Proof. destruct k;induction bs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|exact IHbs]|apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|exact IHbs]]. Qed.
Lemma directory {A:Set} w ds:clean RadixPositionPorts.pos RadixPositionPorts.aux 4(@RadixPositionScan.directory A w ds)=true.
Proof. induction ds;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.three;[reflexivity|reflexivity|apply position_word|apply position_word|assumption]]. Qed.
Lemma flags {A:Set} xs:clean RadixPositionPorts.pos RadixPositionPorts.aux 4(@RadixPositionScan.flags A xs)=true.
Proof. induction xs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|assumption]]. Qed.
Lemma memory {A:Set} t:clean RadixPositionPorts.pos RadixPositionPorts.aux 4(@RadixPositionScan.store A t)=true.
Proof. unfold RadixPositionScan.store;apply(@RadixStoreErase.lift _ _ _ RadixPositionPorts.Mem RadixRAMTrie.pos RadixPositionPorts.pos RadixRAMTrie.aux RadixPositionPorts.aux _ _ (fun _=>eq_refl)(fun _=>eq_refl)),RadixStoreErase.trie. Qed.
Lemma bits {A:Set} bs:clean RadixSpanWalk.pos RadixSpanWalk.aux 4(@RadixSpanWalk.word A bs)=true.
Proof. induction bs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|assumption]]. Qed.
Lemma words {A:Set} xs:clean RadixSpanWalk.pos RadixSpanWalk.aux 4(@RadixSpanWalk.words A xs)=true.
Proof. induction xs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.two;[reflexivity|reflexivity|apply bits|assumption]]. Qed.
Lemma spans {A:Set} m:clean RadixSpanWalk.pos RadixSpanWalk.aux 4(@RadixSpanBank.store A m)=true.
Proof. induction m;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|apply bits]|apply RadixStoreErase.two;[reflexivity|reflexivity|assumption|assumption]]. Qed.
Lemma count {A:Set} bs:clean RadixPositionPorts.pos RadixPositionPorts.aux 4(RadixPositionFlow.original(@RadixArgumentFlow.bytes A bs))=true.
Proof. induction bs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|assumption]]. Qed.
Lemma trans {A:Set} o t:clean RadixSpanWalk.pos RadixSpanWalk.aux 4 t=true->clean RadixPositionPorts.pos RadixPositionPorts.aux 4(@RadixPositionFlow.trans A o t)=true.
Proof. intro G;unfold RadixPositionFlow.trans,RadixDepthFlow.transport;
 apply(@RadixStoreErase.lift _ _ _ RadixPositionPorts.Old RadixDepthHost.pos RadixPositionPorts.pos RadixDepthHost.aux RadixPositionPorts.aux _ _ (fun _=>eq_refl)(fun _=>eq_refl));
 apply(@RadixStoreErase.lift _ _ _ RadixDepthHost.Base RadixJointNameHost.pos RadixDepthHost.pos RadixJointNameHost.aux RadixDepthHost.aux _ _ (fun _=>eq_refl)(fun _=>eq_refl));apply RadixStoreErase.owned_sub;
 apply(@RadixStoreErase.lift _ _ _ RadixJointNameHost.Calc RadixSpanWalk.pos RadixJointNameHost.pos RadixSpanWalk.aux RadixJointNameHost.aux _ _ (fun _=>eq_refl)(fun _=>eq_refl)),G. Qed.
Section Master.
Variable b:nat.
Definition positioned(t:term RadixPositionPorts.label(term RadixPoolHost.label unit)):=RadixMasterSocket.draw b(rename RadixAtlasPorts.Old(rename RadixSliceHost.Old t)).
Lemma placed t:clean RadixPositionPorts.pos RadixPositionPorts.aux 4 t=true->clean (@RadixMasterFeed.pos b)(@RadixMasterFeed.aux b)4(positioned t)=true.
Proof. intro G;unfold positioned;apply RadixMasterErase.atlas_draw;
 apply(@RadixStoreErase.lift _ _ _ RadixAtlasPorts.Old RadixSliceHost.pos RadixAtlasPorts.pos RadixSliceHost.aux RadixAtlasPorts.aux _ _ (fun _=>eq_refl)(fun _=>eq_refl));
 apply(@RadixStoreErase.lift _ _ _ RadixSliceHost.Old RadixPositionPorts.pos RadixSliceHost.pos RadixPositionPorts.aux RadixSliceHost.aux _ _ (fun _=>eq_refl)(fun _=>eq_refl)),G. Qed.
Definition children {S A:Set}(t:term S A):=match t with node _ xs=>xs|_=>[]end.
Theorem archived k lib m rs rr bank:Forall(fun x=>clean (@RadixMasterFeed.pos b)(@RadixMasterFeed.aux b)4 x=true)(firstn 9(children(RadixMasterSocket.parked b k lib m rs rr bank))).
Proof. cbn[RadixMasterSocket.parked RadixMasterSocket.draw RadixSliceFlow.packed RadixSliceHost.c rename sub_term map firstn children];
 repeat constructor;apply placed;first[apply memory|apply directory|apply flags|apply count|apply trans;first[apply spans|apply words|apply bits]]. Qed.
End Master.
Print Assumptions archived.
