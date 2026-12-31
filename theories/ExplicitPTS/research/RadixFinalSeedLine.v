From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion Serial RecordCodec CompactRecords RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOccurrenceGroups RadixReplyTraversal RadixOpenPorts.
From PTSrk.ExplicitPTS.research Require RadixLevelGather RadixSeedFeed RadixSeedFeedBank RadixSliceRows RadixSliceRun RadixSliceForest RadixPorts RadixGatherSeedPorts RadixGatherSeedHost RadixLevelHost RadixRankPorts RadixInstalledRank RadixCatalogSeed RadixCatalog RadixCatalogCost RadixPaddedGather RadixScatterNextInputs RadixOperands.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
From PTSrk.ExplicitPTS.research Require Import RadixSeedFeedNative.
Section Host.
Context {T:Set}(i:S.symbol->T)(r:RadixSliceRows.label->T)(k:N.symbol->T)(p:T->bool)(t:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (polar:forall s,p(i s)=S.positive s)(including:forall a b g,S.table a b=Some g->t(i a)(i b)=Some(place i g))
 (reads:forall a,i(S.From a)=r(raw_tag a))(writes:forall a,i(S.std a)=k(N.sort a))(boot:i S.Boot=k(N.Init G.Boot)).
Theorem prepared {X:Set} b q os(o:term T X):0<b->C.operands_size os<=q->
 let w:=NetBits.width b q in let f:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits b q in
 Forall(fun x=>x<2^(w+5))(C.catalog_bank os)->
 exists d,RadixScatterNextLinearTrace.line p t(entry i r f rw(RadixSliceForest.operand_words(w+5)os)o)d(output k f rw(RadixCatalogSeed.tokens os rw)o) /\ d<=120*(q+1)*(w+5).
Proof. intros B0 Fit w f rw Codes;set(xs:=RadixSliceForest.operand_words(w+5)os).
 assert(Cap:length xs<=2^f)by(unfold xs;rewrite read_words,length_map;pose proof(@RadixCatalogSeed.capacity q os Fit)as K;fold f in K;lia).
 destruct(@B.prepare unit f rw xs(var tt)Cap)as[d[Run Bound]].
 pose proof(@S.U.install _ _ _ _ i S.positive p S.table t polar including (fun _:unit=>o)_ _ _ Run)as R0.
 rewrite (@expose_seed _ i k writes boot) in R0;unfold B.entry in R0;unfold graft in R0 at 1;cbn [place sub_graph rename sub_term map S.c]in R0;rewrite (@token_stream _ i r reads),!strict_gauge in R0.
 unfold xs in R0;rewrite(@converted (w+5) rw os Codes)in R0;pose proof(@canonical q os rw Fit)as Can;fold f in Can;rewrite Can in R0.
 exists d;split;[exact R0|eapply Nat.le_trans;[exact Bound|apply cost_bound;assumption]]. Qed.
Theorem serial {X:Set} b ws lib(o:term T X):CompactRecords.parse(RecordCodec.records ws)=Some lib->0<b->
 let q:=length ws in let w:=NetBits.width b q in let os:=RadixOperands.file_operands lib in let f:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits b q in
 Forall (fun x=>x<2^w)ws->exists d,RadixScatterNextLinearTrace.line p t(entry i r f rw(RadixSliceForest.operand_words(w+5)os)o)d(output k f rw(RadixCatalogSeed.tokens os rw)o) /\ d<=120*(q+1)*(w+5).
Proof. intros Parse B0 q w os f rw Values;apply prepared;auto.
 - pose proof(RadixOperands.file_operand_budget lib)as Pool;pose proof(CompactRecords.parse_storage _ _ Parse)as Raw;unfold RecordCodec.records in Raw;rewrite length_map,length_seq in Raw;unfold os,q;assert(length ws/4<=length ws)by(apply Nat.Div0.div_le_upper_bound;lia);lia.
 - pose proof(@RadixCatalogCost.catalog_labels_fit _ _ w Parse (@RAMPreparedFile.payloads_fit ws w Values))as Codes;unfold os;eapply Forall_impl;[|exact Codes];intros a Bound;eapply Nat.lt_le_trans;[exact Bound|apply Nat.pow_le_mono_r;lia]. Qed.
End Host.
Print Assumptions serial.
