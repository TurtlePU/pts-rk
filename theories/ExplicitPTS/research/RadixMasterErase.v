From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixStoreErase RadixMasterSocket RadixMasterHeader RadixScatterNextAtlasStream RadixScatterNextMasterJob RadixScatterNextMaster RadixCatalogCost RadixCatalogRun RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma view_ok {A:Set}f xs:RadixPositiveErase.owned RadixPorts.positive RadixPorts.aux 4(@RadixScatterNextAtlasStream.view_wire A f xs)=true.
Proof. induction xs as[|[s n]xs IH];[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.two;[reflexivity|reflexivity|apply RadixStoreErase.two;[reflexivity|reflexivity|apply RadixStoreErase.bits|apply RadixStoreErase.bits]|exact IH]]. Qed.
Lemma atlas_ok {A:Set}f xs:RadixPositiveErase.owned RadixPorts.positive RadixPorts.aux 4(@RadixScatterNextAtlasStream.atlas_wire A f xs)=true.
Proof. induction xs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.two;[reflexivity|reflexivity|apply view_ok|exact IHxs]]. Qed.
Lemma native_data {A:Set}(x:term RadixPorts.symbol A):RadixPositiveErase.owned RadixPorts.positive RadixPorts.aux 4 x=true->RadixPositiveErase.owned RadixScatterNextMaster.positive RadixScatterNextMaster.arity 4(rename RadixScatterNextMaster.sort x)=true.
Proof. apply RadixStoreErase.lift;destruct s;reflexivity. Qed.
Theorem package {A:Set}f cap vs ww:RadixPositiveErase.owned RadixScatterNextMaster.positive RadixScatterNextMaster.arity 4(@RadixScatterNextMasterJob.source A f cap vs ww)=true.
Proof. apply RadixStoreErase.two;[reflexivity|reflexivity|apply native_data,atlas_ok|apply RadixStoreErase.two;[reflexivity|reflexivity|apply native_data,RadixStoreErase.bits|apply native_data,RadixStoreErase.bits]]. Qed.
Theorem package_size {A:Set}f cap vs ww:agents(@RadixScatterNextMasterJob.source A f cap vs ww)=5+2*length vs+(2*f+4)*SparseViewNames.piece_count vs+f+length ww.
Proof. unfold RadixScatterNextMasterJob.source,RadixScatterNextMasterJob.raw,RadixScatterNextMaster.pair,RadixScatterNextMaster.word;cbn[agents fold_right map];rewrite !count_ports,RadixScatterNextAtlasStream.atlas_size,!RadixScatterNextAtlasStream.bit_size,digits_length;lia. Qed.
Theorem package_bound {A:Set} b q os ww:0<b->RadixCatalog.operands_size os<=q->length ww=NetBits.width b q->
 let f:=RadixScatterNextInputs.field_for_words q in agents(@RadixScatterNextMasterJob.source A f(length(RadixCatalog.catalog_bank os))(RadixCatalog.padded_atlas os)ww)<=160*(q+1)*(NetBits.width b q+5).
Proof. intros B N W f;rewrite package_size,W;pose proof(RadixCatalog.atlas_piece_budget os)as P;destruct(RadixPaddedGather.catalog_limits os)as[V _].
 set(w:=NetBits.width b q);set(e:=NetBits.exponent q);assert(T:w=b*e)by reflexivity;assert(E0:0<e)by apply NetBits.exponent_pos;assert(EW:e<=w)by nia;assert(F0:f=6+2*e)by reflexivity.
 assert(Big:(2*f+4)*SparseViewNames.piece_count(RadixCatalog.padded_atlas os)<=(2*(6+2*w)+4)*(6*q))by(apply Nat.mul_le_mono;lia);nia. Qed.
Section Source.
Variable b:nat.
Local Abbreviation store:=(@RadixPositiveErase.owned (RadixMasterFeed.label b) unit(@RadixMasterFeed.pos b)(@RadixMasterFeed.aux b)4).
Lemma blank {A:Set}n:RadixPositiveErase.owned (@RadixMasterFeed.pos b)(@RadixMasterFeed.aux b)4(@RadixMasterHeader.blank b A n)=true.
Proof. unfold RadixMasterHeader.blank;apply(@RadixStoreErase.lift _ _ _ _ RadixPorts.positive _ RadixPorts.aux);[destruct s;reflexivity|destruct s;reflexivity|apply RadixStoreErase.bits]. Qed.
Lemma original {A:Set}bs:RadixPositiveErase.owned (@RadixMasterFeed.pos b)(@RadixMasterFeed.aux b)4(@RadixMasterHeader.original b A bs)=true.
Proof. induction bs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|apply IHbs]]. Qed.
Lemma atlas_draw h:RadixPositiveErase.owned RadixAtlasPorts.pos RadixAtlasPorts.aux 4 h=true->store(RadixMasterSocket.draw b h)=true.
Proof. unfold RadixMasterSocket.draw;intro G;apply(@RadixStoreErase.lift _ _ _ (@RadixMasterFeed.Front b) RadixSerialCatalogPorts.pos (@RadixMasterFeed.pos b) RadixSerialCatalogPorts.aux (@RadixMasterFeed.aux b) _ _ (fun _=>eq_refl)(fun _=>eq_refl));apply RadixStoreErase.owned_sub;
 apply(@RadixStoreErase.lift _ _ _ _ RadixAtlasPorts.pos _ RadixAtlasPorts.aux _ _ _ RadixSerialCatalogPorts.polarity RadixSerialCatalogPorts.arity),G. Qed.
Lemma part hold t:RadixPositiveErase.owned RadixSliceRows.pos RadixSliceRows.aux 4 t=true->store(RadixMasterSocket.draw b(RadixAtlasEncoding.draw hold t))=true.
Proof. intro G;apply atlas_draw;unfold RadixAtlasEncoding.draw,RadixSliceFlow.lift;
 apply(@RadixStoreErase.lift _ _ _ RadixAtlasPorts.Old RadixSliceHost.pos RadixAtlasPorts.pos RadixSliceHost.aux RadixAtlasPorts.aux _ _ (fun _=>eq_refl)(fun _=>eq_refl));apply RadixStoreErase.owned_sub;
 apply(@RadixStoreErase.lift _ _ _ _ RadixSliceRows.pos _ RadixSliceRows.aux _ _ _ RadixSliceHost.polarity RadixSliceHost.arity),G. Qed.
Lemma forest hold t:RadixPositiveErase.owned RadixForestPorts.pos RadixForestPorts.aux 4 t=true->store(RadixMasterSocket.forest b hold t)=true.
Proof. intro G;unfold RadixMasterSocket.forest;apply atlas_draw,RadixStoreErase.owned_sub;apply(@RadixStoreErase.lift _ _ _ _ RadixForestPorts.pos _ RadixForestPorts.aux _ _ _ RadixAtlasPorts.polarity RadixAtlasPorts.arity),G. Qed.
Lemma atom {A:Set}bs:RadixPositiveErase.owned RadixSliceRows.pos RadixSliceRows.aux 4(@RadixSliceRun.word A bs)=true.
Proof. induction bs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|apply IHbs]]. Qed.
Lemma relative {A:Set}bs:RadixPositiveErase.owned RadixSliceRows.pos RadixSliceRows.aux 4(@RadixSliceRun.relative A bs)=true.
Proof. induction bs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|apply IHbs]]. Qed.
Lemma bytes {A:Set}bs:RadixPositiveErase.owned RadixSliceRows.pos RadixSliceRows.aux 4(@RadixSliceRun.bytes A bs)=true.
Proof. induction bs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|apply IHbs]]. Qed.
Lemma words {A:Set}xs:RadixPositiveErase.owned RadixSliceRows.pos RadixSliceRows.aux 4(@RadixSliceRun.words A xs)=true.
Proof. induction xs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.two;[reflexivity|reflexivity|apply bytes|apply IHxs]]. Qed.
Lemma rows {A:Set}f xs:RadixPositiveErase.owned RadixSliceRows.pos RadixSliceRows.aux 4(@RadixSliceRun.rows A f xs)=true.
Proof. induction xs as[|[id[p n]]xs IH];[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.three;[reflexivity|reflexivity|apply relative|apply RadixStoreErase.two;[reflexivity|reflexivity|apply relative|apply relative]|exact IH]]. Qed.
Lemma sortword {A:Set}bs:RadixPositiveErase.owned RadixForestPorts.pos RadixForestPorts.aux 4(rename RadixForestPorts.Bundle(@RadixBundleRun.word A bs))=true.
Proof. induction bs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|apply IHbs]]. Qed.
Lemma groupword {A:Set}bs:RadixPositiveErase.owned RadixForestPorts.pos RadixForestPorts.aux 4(rename RadixForestPorts.Bundle(@RadixBundleRun.gword A bs))=true.
Proof. induction bs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|apply IHbs]]. Qed.
Lemma directory {A:Set}f ds:RadixPositiveErase.owned RadixForestPorts.pos RadixForestPorts.aux 4(@RadixForestRun.directory A f ds)=true.
Proof. induction ds as[|[o n]ds IH];[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.three;[reflexivity|reflexivity|destruct o;[apply RadixStoreErase.one;[reflexivity|reflexivity|apply groupword]|apply RadixStoreErase.leaf;reflexivity]|apply sortword|exact IH]]. Qed.
Lemma indexes {A:Set}f rs pin xs:RadixPositiveErase.owned RadixForestPorts.pos RadixForestPorts.aux 4(RadixForestCatalog.dirs f rs pin xs(@RadixForestPorts.c A RadixForestPorts.Empty[]))=true.
Proof. induction xs as[|[t at_]xs IH];[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.four;[reflexivity|reflexivity|apply sortword|apply sortword|apply directory|exact IH]]. Qed.
(** The ninth field in Held contains the still-bound output and the parser
    context. Its owner supplies that continuation separately. *)
Definition discardable k lib m rs rr bank:=match RadixMasterSocket.keep b k lib m rs rr bank with var _=>[]|node _ xs=>firstn 8 xs end.
Theorem held k lib m rs rr bank:forallb store(discardable k lib m rs rr bank)=true.
Proof. unfold discardable,RadixMasterSocket.keep,RadixMasterHeader.kept,RadixMasterFeed.c;cbn [firstn forallb].
 rewrite !andb_true_iff;repeat first[assumption|split|reflexivity|apply forest,indexes|apply forest,sortword|apply part,words|apply part,rows|apply part,atom]. Qed.
Definition retained q lib m rs rr bank:=let e:=NetBits.exponent q in let w:=NetBits.width(S b)q in let k:=S(S(S w))in
 RadixMasterHeader.blank b(6+2*e)::RadixMasterHeader.blank b(w+4*e)::RadixMasterHeader.original b(digits k(RadixArgumentLayout.total(RadixJointInput.args lib)))::discardable k lib m rs rr bank.
Corollary retained_owned q lib m rs rr bank:forallb store(retained q lib m rs rr bank)=true.
Proof. unfold retained;cbn[forallb];rewrite !blank,original,held;reflexivity. Qed.
Lemma launch_parts f vs pin ww (fg rg orig stored:term(RadixMasterFeed.label b)unit):
 agents fg+agents rg+agents orig+agents stored<=size(@RadixMasterHeader.launched b unit f vs pin ww fg rg orig stored).
Proof. unfold RadixMasterHeader.launched;cbn [size agents fold_right map RadixMasterFeed.c];lia. Qed.
Lemma prefix_mass {A:Set}n (xs:list(term(RadixMasterFeed.label b)A)):fold_right Nat.add 0(map agents(firstn n xs))<=fold_right Nat.add 0(map agents xs).
Proof. revert xs;induction n;intros[|x xs];cbn;try lia;specialize(IHn xs);lia. Qed.
Theorem retained_mass q lib m rs rr bank:fold_right Nat.add 0(map agents(retained q lib m rs rr bank))<=size(RadixMasterSocket.launch b q lib m rs rr bank).
Proof. unfold retained,RadixMasterSocket.launch;cbn zeta;apply Nat.le_trans with(m:=agents(@RadixMasterHeader.blank b unit(6+2*NetBits.exponent q))+agents(@RadixMasterHeader.blank b unit(NetBits.width(S b)q+4*NetBits.exponent q))+agents(@RadixMasterHeader.original b unit(digits(S(S(S(NetBits.width(S b)q))))(RadixArgumentLayout.total(RadixJointInput.args lib))))+agents(RadixMasterSocket.keep b(S(S(S(NetBits.width(S b)q))))lib m rs rr bank));[|apply launch_parts].
 unfold discardable;generalize(RadixMasterSocket.keep b(S(S(S(NetBits.width(S b)q))))lib m rs rr bank).
 intros[x|s xs];cbn [map fold_right agents];[lia|pose proof(prefix_mass 8 xs);lia]. Qed.
End Source.
Print Assumptions held.
Print Assumptions retained_mass.
Print Assumptions package_bound.
