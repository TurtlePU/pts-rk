From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordCodec CompactRecords RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require Import RadixExecutePorts.
From PTSrk.ExplicitPTS.research Require RadixOpenPorts RadixReplyTraversal RadixInstalledRank RadixSeedFeedNative RadixMasterCompile RadixMasterSocket RadixMasterHeader RadixAtlasEncoding RadixSliceRun RadixSliceForest RadixPorts RadixLevelDriver RadixLevelGather RadixStoredLevel RadixCatalogCost RadixCatalog RadixScatterNextInputs RadixGatherSeedHost RadixCatalogSeed RadixOperands.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Join.
Variable b:nat.
Local Abbreviation sym:=(label b).
Local Abbreviation j:=(@source b).
Local Abbreviation i:=(@master b).
Local Abbreviation k:=(@native b).
Local Abbreviation p:=(@pos b).
Local Abbreviation table_:=(@table b).
Definition resource {A:Set}(prog pkg Fw rw orig:term sym A)(fields:list(term sym A)):=equation(node(Resources b)([prog;pkg;Fw;rw;orig]++fields))(node(Advance b)[]).
Lemma opening_wire {A:Set}(prog pkg Fw rw orig dirs ix zero cap tokens marker lo hi saved:term sym A):RadixBackendWire.path p table_
 (equation(node(i(RadixScatterNextMaster.Ctl RadixScatterNextMaster.Compiled))[prog;pkg])(node(j(@RadixMasterFeed.C b RadixMasterFeed.Run))[Fw;rw;orig;node(j(@RadixMasterFeed.C b RadixMasterFeed.Held))[dirs;ix;zero;cap;tokens;marker;lo;hi;saved]])) 2 2
 (resource prog pkg Fw rw orig[dirs;ix;zero;cap;tokens;marker;lo;hi;saved]).
Proof. eapply RadixBackendWire.step with(v:=1)(w:=1);[apply RadixBackendWire.firing;reflexivity|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]. Qed.
Lemma opening {A:Set}(prog pkg Fw rw orig dirs ix zero cap tokens marker lo hi saved:term sym A):RAMPortTrace.path p table_
 (equation(node(i(RadixScatterNextMaster.Ctl RadixScatterNextMaster.Compiled))[prog;pkg])(node(j(@RadixMasterFeed.C b RadixMasterFeed.Run))[Fw;rw;orig;node(j(@RadixMasterFeed.C b RadixMasterFeed.Held))[dirs;ix;zero;cap;tokens;marker;lo;hi;saved]])) 2 2
 (resource prog pkg Fw rw orig[dirs;ix;zero;cap;tokens;marker;lo;hi;saved]).
Proof. apply RadixBackendWire.physical,opening_wire. Qed.
Definition original_rows s:=@RadixMasterFeed.Front b (row s).
Lemma as_word(hold:term RadixSliceHost.label (term RadixPoolHost.label unit))bs:
 RadixMasterSocket.draw b(RadixAtlasEncoding.draw hold(RadixSliceRun.bytes bs))=rename original_rows(RadixSliceRun.bytes bs).
Proof. induction bs;[reflexivity|lazymatch goal with |- _ = ?rhs=>change(node(original_rows(RadixSeedFeedNative.raw_tag(RadixSeedFeed.Bit a)))[RadixMasterSocket.draw b(RadixAtlasEncoding.draw hold(RadixSliceRun.bytes bs))]=rhs)end;rewrite IHbs;reflexivity]. Qed.
Lemma as_words(hold:term RadixSliceHost.label (term RadixPoolHost.label unit))xs:
 RadixMasterSocket.draw b(RadixAtlasEncoding.draw hold(RadixSliceRun.words xs))=rename original_rows(RadixSliceRun.words xs).
Proof. induction xs;[reflexivity|lazymatch goal with |- _ = ?rhs=>change(node(original_rows(RadixSeedFeedNative.raw_tag RadixSeedFeed.Cons))[RadixMasterSocket.draw b(RadixAtlasEncoding.draw hold(RadixSliceRun.bytes a));RadixMasterSocket.draw b(RadixAtlasEncoding.draw hold(RadixSliceRun.words xs))]=rhs)end;rewrite as_word,IHxs;reflexivity]. Qed.
Lemma from_slice t lib m rs rr bank:rename j(RadixMasterSocket.operand_stream b t lib m rs rr bank)=
 rename(@raw b)(RadixSliceRun.words(RadixSliceForest.operand_words(S(S t))(RadixOperands.file_operands lib))).
Proof. unfold RadixMasterSocket.operand_stream;rewrite as_words,rename_twice;reflexivity. Qed.
Lemma blank_wire {A:Set}n:rename j(@RadixMasterHeader.blank b A n)=rename(@seed b)(RadixSeedFeed.gauge n).
Proof. induction n;[reflexivity|lazymatch goal with |- _ = ?rhs=>change(node(j(RadixMasterHeader.froms b(RadixPorts.Digit false)))[rename j(@RadixMasterHeader.blank b A n)]=rhs)end;rewrite IHn;reflexivity]. Qed.
Lemma read a:seed b(RadixSeedFeed.From a)=raw b(RadixSeedFeedNative.raw_tag a). Proof. unfold raw,seed;now rewrite row_token. Qed.
Lemma write a:seed b(RadixSeedFeed.std a)=k(RadixSeedFeedNative.N.sort a). Proof. destruct a;reflexivity. Qed.
(** [kept_fields] only describes the endpoint. [opened] charges the actual
    two contractions that expose all of its wires on the common host. *)
Definition kept_fields t lib m rs rr bank:=match RadixMasterSocket.keep b t lib m rs rr bank with var _=>[]|node _ xs=>map(rename j)xs end.
Definition ready q lib m rs rr bank:=let e:=NetBits.exponent q in let w:=NetBits.width(S b)q in let t:=S(S(S w))in let Fw:=6+2*e in
 let rw:=RadixCatalogCost.field_bits(S b)q in let os:=RadixOperands.file_operands lib in
 let prog:=rename i(RadixScatterNextFinish.native_program(RadixLevelGather.aw Fw)rw(RadixScatterNextFinish.batch_list os Fw))in
 let pkg:=rename i(RadixScatterNextMasterJob.source Fw(length(RadixCatalog.catalog_bank os))(RadixCatalog.padded_atlas os)(repeat false w))in
 let a:=RadixArgumentLayout.total(RadixJointInput.args lib)in resource prog pkg(rename j(RadixMasterHeader.blank b Fw))(rename j(RadixMasterHeader.blank b(w+4*e)))(rename j(RadixMasterHeader.original b(digits t a)))(kept_fields t lib m rs rr bank).
Theorem opened q lib m rs rr bank:RAMPortTrace.path p table_(@RadixMasterCompile.compiled sym b j i q lib m rs rr bank)2 2(ready q lib m rs rr bank).
Proof. apply opening. Qed.
Definition token_socket q lib m rs rr bank(o:term sym unit):=let e:=NetBits.exponent q in let w:=NetBits.width(S b)q in let t:=S(S(S w))in
 equation(rename j(RadixMasterSocket.operand_stream b t lib m rs rr bank))(node(Seed b RadixSeedFeed.Begin)[rename j(RadixMasterHeader.blank b(6+2*e));rename j(RadixMasterHeader.blank b(w+4*e));o]).
Theorem prepare q lib m rs rr bank(o:term sym unit):let w:=NetBits.width(S b)q in let os:=RadixOperands.file_operands lib in
 let f:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits(S b)q in RadixCatalog.operands_size os<=q->Forall(fun x=>x<2^(w+5))(RadixCatalog.catalog_bank os)->
 exists d,RAMPortTrace.path p table_(token_socket q lib m rs rr bank o)d d(RadixSeedFeedNative.output k f rw(RadixCatalogSeed.tokens os rw)o) /\ d<=120*(q+1)*(w+5).
Proof. intros w os f rw Fit Codes;pose proof(@RadixSeedFeedNative.prepared sym (@seed b)(@raw b)k p table_ (@seed_pol b)(@seed_hit b) read write eq_refl unit(S b)q os o ltac:(lia)Fit Codes)as Run.
 unfold token_socket,RadixSeedFeedNative.entry;fold w;rewrite from_slice,!blank_wire. assert(R:w+4*NetBits.exponent q=rw)by(unfold rw,w,RadixCatalogCost.field_bits,NetBits.width;nia).
 rewrite R;replace(S(S(S(S(S w)))))with(w+5)by lia;exact Run. Qed.
Lemma native_output {A:Set}f rw tr(o:term RadixLevelHost.symbol A):RadixSeedFeedNative.output k f rw tr(rename k o)=place k(RadixGatherSeedHost.input rw f tr o).
Proof. unfold RadixSeedFeedNative.output,RadixGatherSeedHost.input,graft;destruct tr;cbn [place rename sub_graph sub_term map];unfold RadixGatherSeedHost.obj,RadixInstalledRank.counter;rewrite !RadixOpenPorts.lit_term,!RadixReplyTraversal.sub_material;reflexivity. Qed.
(** The original serial payload bounds discharge both numeric hypotheses of
    [prepare], including the extra marker at the beginning of the token bank. *)
Corollary serial ws lib m rs rr bank(o:term sym unit):
 CompactRecords.parse(RecordCodec.records ws)=Some lib->
 let q:=length ws in let w:=NetBits.width(S b)q in let os:=RadixOperands.file_operands lib in
 let f:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits(S b)q in
 Forall(fun x=>x<2^w)ws->exists d,RAMPortTrace.path p table_(token_socket q lib m rs rr bank o)d d
 (RadixSeedFeedNative.output k f rw(RadixCatalogSeed.tokens os rw)o) /\ d<=120*(q+1)*(w+5).
Proof. intros Parse q w os f rw Values;apply prepare.
 - pose proof(RadixOperands.file_operand_budget lib)as Pool;pose proof(CompactRecords.parse_storage _ _ Parse)as Raw;unfold RecordCodec.records in Raw;rewrite length_map,length_seq in Raw;unfold q;assert(length ws/4<=length ws)by(apply Nat.Div0.div_le_upper_bound;lia);lia.
 - pose proof(@RadixCatalogCost.catalog_labels_fit _ _ w Parse (@RAMPreparedFile.payloads_fit ws w Values))as Codes;fold w;eapply Forall_impl;[|exact Codes];intros a Bound;eapply Nat.lt_le_trans;[exact Bound|apply Nat.pow_le_mono_r;lia]. Qed.
End Join.
Print Assumptions opened.
Print Assumptions prepare.
Print Assumptions serial.
