From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBits Serial RAMPortGraph RAMPortTrace RecordCodec CompactRecords
 CompactScope RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOccurrenceGroups RadixCatalogCost RadixCatalog
 RadixCatalogRun RadixCatalogVerdict RadixVerdictBounds RadixPaddedGather.
From PTSrk.ExplicitPTS.research Require RadixFile RadixAddressed RadixOperands RadixVerdictFile RadixVerdictRoots
 RadixVerdictHost RadixLevelHost.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition rows lib q:=match pack_rows(NetBits.exponent q)(RadixVerdictFile.prepared lib) with
 |Some u=>u|None=>Leaf(RadixVerdictFile.guard false)end.
Definition input {A:Set} b q lib(o:term RadixLevelHost.symbol A):=
 RadixCatalogVerdict.start b q (RadixOperands.file_operands lib)(rows lib q)o.
Lemma prepared_answer lib:
 let ts:=RadixOperands.file_operands lib in let old:=old_catalog ts(RadixCatalog.exponent ts) in
 forallb(RadixVerdictRoots.agree old)(RadixVerdictFile.prepared lib)=CompactScope.check lib.
Proof.
 intros ts old;rewrite RadixVerdictFile.correct. rewrite RadixAddressed.evaluate_agrees by reflexivity.
 unfold RadixFile.evaluate;change (RadixFile.check_file lib=CompactScope.check lib).
 apply RadixFile.check_file_agrees.
Qed.
(** Operand tokens, resolved child descriptors, and root requests with their
    guard fields are data in the initial graph. This bound includes building
    every numbered directory, the naming passes, and disposing of all archives. *)
Definition program_input {A:Set} b q lib(o:term RadixLevelHost.symbol A):=
 let t:=rows lib q in RadixCatalogVerdict.seeded b q (RadixOperands.file_operands lib) RadixCatalogRelease.empty(RadixCatalogVerdict.verdict_ports b q t o).
Lemma data b ws lib:0<b->CompactRecords.parse(RecordCodec.records ws)=Some lib->
 let q:=length ws in let m:=NetBits.exponent q in let ts:=RadixOperands.file_operands lib in let t:=rows lib q in
 Forall(fun x=>x<2^(b*m))ws->
 operands_size ts<=q /\ Forall(fun x=>x<2^field_bits b q)(catalog_bank ts) /\
 seq_of t=RadixVerdictFile.prepared lib /\ Forall(RadixVerdictRoots.fits(field_bits b q)(RadixScatterNextInputs.field_for_words q))(seq_of t) /\
 leaves t<=size_bound q /\ height t<=width_bound b q.
Proof. intros B Parse q m ts0 t0 Words.
 set(ts:=RadixOperands.file_operands lib);set(xs:=RadixVerdictFile.prepared lib).
 destruct(@RadixVerdictBounds.serial ws lib b Parse)as [Fit [L Cap]];fold xs q m in Fit,L,Cap.
 pose proof(@pack_rows_contents _ m xs Cap)as P;pose proof(@pack_rows_height _ m xs)as H.
 destruct(pack_rows m xs)as [t|]eqn:T;[|cbn [opt_contents]in P;unfold xs,RadixVerdictFile.prepared in P;discriminate].
 cbn [opt_contents] in P;cbn [opt_height]in H.
 assert(E:rows lib q=t)by(unfold rows;fold xs m;now rewrite T).
 assert(M:operands_size ts<=q).
 { pose proof(RadixOperands.file_operand_budget lib)as Pool;pose proof(CompactRecords.parse_storage _ _ Parse)as Size.
   unfold RecordCodec.records in Size;rewrite length_map,length_seq in Size.
   assert(length ws/4<=length ws)by(apply Nat.Div0.div_le_upper_bound;lia);unfold ts,q;lia. }
 assert(Width:Forall(fun x=>x<2^field_bits b q)(catalog_bank ts)).
 { pose proof(@catalog_labels_fit _ _ (b*m) Parse (@payloads_fit ws (b*m) Words))as W.
   eapply Forall_impl;[|exact W];intros x K;eapply Nat.lt_le_trans;[exact K|apply Nat.pow_le_mono_r;try lia].
   unfold field_bits;fold m;pose proof(NetBits.exponent_pos q)as HM;fold m in HM;nia. }
 unfold t0;rewrite E;split;[exact M|split;[exact Width|split;[exact P|split;[now rewrite P|split]]]].
 - rewrite <-seq_length,P;unfold size_bound;lia.
 - eapply Nat.le_trans;[exact H|];unfold width_bound;fold m;nia. Qed.
Theorem file {A:Set} b:0<b->exists C,forall ws lib(o:term RadixLevelHost.symbol A),
 CompactRecords.parse(RecordCodec.records ws)=Some lib->
 let q:=length ws in let m:=NetBits.exponent q in let n:=Serial.bits b q in
 Forall(fun x=>x<2^(b*m))ws->
 exists d w,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table(input b q lib o)d w
 (RadixVerdictHost.answer(CompactScope.check lib)o) /\ d<=C*(n+1) /\ w<=C*(n+1)*Nat.log2_up(n+2).
Proof. intro B;destruct(@RadixCatalogVerdict.run A b B)as[C Compute];exists C;intros ws lib o Parse q m n Words.
 destruct(@data b ws lib B Parse Words)as[Fit[Width[Same[Good[K H]]]]].
 destruct(Compute q (RadixOperands.file_operands lib)(rows lib q)o Fit Width Good K H)as[d[w[Run Cost]]].
 fold q in Same;exists d,w;split;[unfold input;rewrite Same,prepared_answer in Run;exact Run|exact Cost]. Qed.
Theorem programmed_file {A:Set} b:0<b->exists C,forall ws lib(o:term RadixLevelHost.symbol A),
 CompactRecords.parse(RecordCodec.records ws)=Some lib->
 let q:=length ws in let m:=NetBits.exponent q in let n:=Serial.bits b q in
 Forall(fun x=>x<2^(b*m))ws->
 exists d w,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table(program_input b q lib o)d w
 (RadixVerdictHost.answer(CompactScope.check lib)o) /\ d<=C*(n+1) /\ w<=C*(n+1)*Nat.log2_up(n+2).
Proof. intro B;destruct(@RadixCatalogVerdict.programmed A b B)as[C Compute];exists C;intros ws lib o Parse q m n Words.
 destruct(@data b ws lib B Parse Words)as[Fit[Width[Same[Good[K H]]]]].
 destruct(Compute q (RadixOperands.file_operands lib)(rows lib q)o Fit Width Good K H)as[d[w[Run Cost]]].
 fold q in Same;exists d,w;split;[unfold program_input;rewrite Same,prepared_answer in Run;exact Run|exact Cost]. Qed.
Print Assumptions file.
Print Assumptions programmed_file.
