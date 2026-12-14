From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk.ExplicitPTS Require Import NetBits CompactRecords RecordCodec.
From PTSrk.ExplicitPTS.research Require RadixAtlasWidth RadixCatalogGeometry RadixScatterNextCatalogRows RadixPaddedGather RadixOperands.
Import ListNotations.
Set Implicit Arguments.
Lemma fits f os:let pin:=RadixCatalog.operands_size os in let cap:=RadixCapacity.cap pin in cap<2^f->
 Forall(Forall(RadixAtlasWidth.fits f))(RadixCatalog.padded_atlas os).
Proof. intros pin cap Bound;pose proof(RadixCatalogGeometry.cap_covers pin)as Cover;fold cap in Cover.
 pose proof(@RadixScatterNextCatalogRows.located_sources pin pin os ltac:(lia)0 ltac:(unfold pin;lia))as Sources.
 pose proof(@RadixPaddedGather.located_bundles cap pin os 0 ltac:(lia)ltac:(fold pin;lia))as Lens.
 unfold RadixCatalog.padded_atlas;rewrite Forall_map;apply Forall_forall;intros v Occ.
 pose proof(proj1(Forall_forall _ _)Sources v Occ)as S0;pose proof(proj1(Forall_forall _ _)Lens v Occ)as L0.
 unfold SparseViewNames.pad_view;apply Forall_app;split.
 - apply Forall_forall;intros p I;pose proof(proj1(Forall_forall _ _)S0 p I)as U;pose proof(proj1(Forall_forall _ _)L0 p I)as V;change(fst p<=pin)in U;change(snd p<=cap)in V;unfold RadixAtlasWidth.fits;lia.
 - constructor;[|constructor];unfold RadixAtlasWidth.fits;cbn[fst snd];rewrite RadixPaddedGather.data_length;fold pin;change(2^RadixCatalog.exponent os)with cap;lia. Qed.
Lemma pin_bound ws lib:CompactRecords.parse(RecordCodec.records ws)=Some lib->RadixCatalog.operands_size(RadixOperands.file_operands lib)<=length ws.
Proof. intro P;pose proof(RadixOperands.file_operand_budget lib)as F;pose proof(CompactRecords.parse_storage _ _ P)as U;unfold RecordCodec.records in U;rewrite length_map,length_seq in U;assert(length ws/4<=length ws)by(apply Nat.Div0.div_le_upper_bound;lia);lia. Qed.
Lemma serial_cap q os w:RadixCatalog.operands_size os<=q->q<2^w->RadixCapacity.cap(RadixCatalog.operands_size os)<2^(S(S(S(S(S w))))).
Proof. intros P Q;pose proof(RadixPaddedGather.power_cover(RadixCatalog.operands_size os))as B;unfold RadixCapacity.cap;cbn[Nat.pow];lia. Qed.
Print Assumptions fits.
