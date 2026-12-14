From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion Serial RecordCodec CompactRecords RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOccurrenceGroups RadixReplyTraversal RadixOpenPorts.
From PTSrk.ExplicitPTS.research Require RadixLevelGather RadixSeedFeed RadixSeedFeedBank RadixSliceRows RadixSliceRun RadixSliceForest RadixPorts RadixGatherSeedPorts RadixGatherSeedHost RadixLevelHost RadixRankPorts RadixInstalledRank RadixCatalogSeed RadixCatalog RadixCatalogCost RadixPaddedGather RadixScatterNextInputs RadixOperands.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module S:=RadixSeedFeed. Module B:=RadixSeedFeedBank. Module C:=RadixCatalog. Module G:=RadixGatherSeedPorts. Module H:=RadixGatherSeedHost. Module N:=RadixLevelHost.
Definition raw_tag t:=RadixSliceRows.C(match t with S.Nil=>RadixSliceRows.TokenNil|S.Cons=>RadixSliceRows.Tokens|S.End=>RadixSliceRows.TokenEnd|S.Bit b=>RadixSliceRows.TokenBit b end).
Lemma read_words f os:RadixSliceForest.operand_words f os=map(digits f)(C.catalog_bank os).
Proof. unfold RadixSliceForest.operand_words,C.catalog_bank;rewrite map_map;reflexivity. Qed.
Lemma row_count f os:length(RadixSliceForest.operand_words f os)=S(C.operands_size os).
Proof. rewrite read_words,length_map;apply RadixPaddedGather.data_length. Qed.
Lemma converted f rw os:Forall(fun x=>x<2^f)(C.catalog_bank os)->map(S.resized rw)(RadixSliceForest.operand_words f os)=map(digits rw)(C.catalog_bank os).
Proof. intro Fit;rewrite read_words,map_map;apply map_ext_in;intros x K;rewrite S.resized_digits,digits_number;[reflexivity|now apply Forall_forall with(x:=x)in Fit]. Qed.
Lemma canonical q ts rw:C.operands_size ts<=q->let f:=RadixScatterNextInputs.field_for_words q in
 pack_rows f(map(digits rw)(C.catalog_bank ts))=RadixCatalogSeed.tokens ts rw.
Proof. intros Fit f;unfold RadixCatalogSeed.tokens;set(h:=Nat.log2_up(S(length(C.catalog_bank ts)))).
 assert(L:h<=f)by(unfold h;apply Nat.log2_up_le_pow2;[lia|apply RadixCatalogSeed.capacity,Fit]).
 replace f with(h+(f-h))by lia;apply B.pack_deeper;rewrite length_map;apply Nat.lt_le_incl,RadixLevelGather.home_space. Qed.
Lemma scan_cost n raw xs:Forall(fun s:list bool=>length s=raw)xs->S.rwcost n xs=1+length xs*(3*n+raw+6).
Proof. induction 1;[reflexivity|];unfold S.rwcost in *;cbn [length map fold_right];rewrite H;lia. Qed.
Lemma cost_bound b q os:0<b->C.operands_size os<=q->let e:=NetBits.exponent q in let w:=NetBits.width b q in let f:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits b q in
 B.bound f rw(RadixSliceForest.operand_words(w+5)os)<=120*(q+1)*(w+5).
Proof. intros B0 Fit e w f rw;set(xs:=RadixSliceForest.operand_words(w+5)os);assert(Width:Forall(fun s:list bool=>length s=w+5)xs)by(unfold xs;rewrite read_words,Forall_map;apply Forall_forall;intros;apply digits_length).
 assert(N:length xs=S(C.operands_size os))by(apply row_count).
 assert(E:0<e)by(apply NetBits.exponent_pos).
 assert(W:w=b*e)by reflexivity;assert(EW:e<=w)by nia;assert(F:f<=6+2*w)by(unfold f,RadixScatterNextInputs.field_for_words;fold e;lia).
 assert(R:rw<=5*w)by(unfold rw,RadixCatalogCost.field_bits;fold e;nia).
 unfold B.bound;rewrite(scan_cost rw Width).
 assert(Each:length xs*(3*rw+(w+5)+6)<=(q+1)*(3*(5*w)+(w+5)+6))by(apply Nat.mul_le_mono;lia).
 nia. Qed.
Section Host.
Context {T:Set}(i:S.symbol->T)(r:RadixSliceRows.label->T)(k:N.symbol->T)(p:T->bool)(t:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (polar:forall s,p(i s)=S.positive s)(including:forall a b g,S.table a b=Some g->t(i a)(i b)=Some(place i g))
 (reads:forall a,i(S.From a)=r(raw_tag a))(writes:forall a,i(S.std a)=k(N.sort a))(boot:i S.Boot=k(N.Init G.Boot)).
Definition entry {X:Set} f rw xs(o:term T X):=equation(rename r(RadixSliceRun.words xs))(node(i(S.C S.Begin))[rename i(S.gauge f);rename i(S.gauge rw);o]).
Definition output {X:Set}f rw tr(o:term T X):=graft k(fun _:unit=>o)(H.input rw f tr(var tt)).
Lemma token_word {A X:Set}(u:A->term T X) bs:sub_term u(rename i(@S.raw A bs))=rename r(RadixSliceRun.bytes bs).
Proof. induction bs;[change(@node T X(i(S.From S.End))[]=node(r(raw_tag S.End))[]);now rewrite reads|];change(node(i(S.From(S.Bit a)))[sub_term u(rename i(S.raw bs))]=node(r(raw_tag(S.Bit a)))[rename r(RadixSliceRun.bytes bs)]);now rewrite reads,IHbs. Qed.
Lemma token_stream {A X:Set}(u:A->term T X)xs:sub_term u(rename i(@S.words A xs))=rename r(RadixSliceRun.words xs).
Proof. induction xs;[change(@node T X(i(S.From S.Nil))[]=node(r(raw_tag S.Nil))[]);now rewrite reads|];change(node(i(S.From S.Cons))[sub_term u(rename i(S.raw a));sub_term u(rename i(S.words xs))]=node(r(raw_tag S.Cons))[rename r(RadixSliceRun.bytes a);rename r(RadixSliceRun.words xs)]);now rewrite reads,token_word,IHxs. Qed.
Lemma strict_gauge {A X:Set}(u:A->term T X)n:sub_term u(rename i(@S.gauge A n))=rename i(S.gauge n).
Proof. induction n;[reflexivity|change(node(i(S.Gauge true))[sub_term u(rename i(S.gauge n))]=node(i(S.Gauge true))[rename i(S.gauge n)]);now rewrite IHn]. Qed.
Lemma token_field {A X:Set}(u:A->term T X)bs:sub_term u(rename i(@S.word A bs))=rename k(H.obj(G.word bs)).
Proof. induction bs;[change(@node T X(i(S.std RadixPorts.EndKey))[]=node(k(N.sort RadixPorts.EndKey))[]);now rewrite writes|].
 change(node(i(S.std(RadixPorts.Digit a)))[sub_term u(rename i(S.word bs))]=node(k(N.sort(RadixPorts.Digit a)))[rename k(H.obj(G.word bs))]);now rewrite writes,IHbs. Qed.
Lemma token_tree {A X:Set}(u:A->term T X)tr:sub_term u(rename i(@B.shape A tr))=rename k(H.obj(G.raw tr)).
Proof. induction tr as[value|tr1 IHtr1 tr2 IHtr2].
 - change(node(i(S.std RadixPorts.Single))[sub_term u(rename i(S.word []));sub_term u(rename i(S.word value))]=node(k(N.sort RadixPorts.Single))[rename k(H.obj(G.word[]));rename k(H.obj(G.word value))]);now rewrite writes,!token_field.
 - change(node(i(S.std RadixPorts.Branch))[sub_term u(rename i(B.shape tr1));sub_term u(rename i(B.shape tr2))]=node(k(N.sort RadixPorts.Branch))[rename k(H.obj(G.raw tr1));rename k(H.obj(G.raw tr2))]);now rewrite writes,IHtr1,IHtr2. Qed.
Lemma expose_seed {A X:Set} f rw tr(u:A->term T X)(x:A):graft i u(B.seed f rw tr(var x))=output f rw tr(u x).
Proof. unfold B.seed,output,H.input,graft;destruct tr as[tr|];cbn [B.bank place sub_graph rename sub_term map];rewrite boot,!token_field,(@H.encoded_bits X (repeat false f));unfold RadixInstalledRank.counter,H.obj;rewrite !lit_term,!sub_material.
 - rewrite token_tree;unfold H.obj;now rewrite !lit_term.
 - change(sub_term u(rename i S.z))with(@node T X(i(S.std RadixPorts.EndKey))[]);now rewrite writes. Qed.
Theorem prepared {X:Set} b q os(o:term T X):0<b->C.operands_size os<=q->
 let w:=NetBits.width b q in let f:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits b q in
 Forall(fun x=>x<2^(w+5))(C.catalog_bank os)->
 exists d,RAMPortTrace.path p t(entry f rw(RadixSliceForest.operand_words(w+5)os)o)d d(output f rw(RadixCatalogSeed.tokens os rw)o) /\ d<=120*(q+1)*(w+5).
Proof. intros B0 Fit w f rw Codes;set(xs:=RadixSliceForest.operand_words(w+5)os).
 assert(Cap:length xs<=2^f)by(unfold xs;rewrite read_words,length_map;pose proof(@RadixCatalogSeed.capacity q os Fit)as K;fold f in K;lia).
 destruct(@B.prepare unit f rw xs(var tt)Cap)as[d[Run Bound]].
 pose proof(@S.U.install _ _ _ _ i S.positive p S.table t polar including (fun _:unit=>o)_ _ _ Run)as R0.
 rewrite expose_seed in R0;unfold B.entry in R0;unfold graft in R0 at 1;cbn [place sub_graph rename sub_term map S.c]in R0;rewrite token_stream,!strict_gauge in R0.
 unfold xs in R0;rewrite(@converted (w+5) rw os Codes)in R0;pose proof(@canonical q os rw Fit)as Can;fold f in Can;rewrite Can in R0.
 exists d;split;[apply S.U.trace,R0|eapply Nat.le_trans;[exact Bound|apply cost_bound;assumption]]. Qed.
Theorem serial {X:Set} b ws lib(o:term T X):CompactRecords.parse(RecordCodec.records ws)=Some lib->0<b->
 let q:=length ws in let w:=NetBits.width b q in let os:=RadixOperands.file_operands lib in let f:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits b q in
 Forall (fun x=>x<2^w)ws->exists d,RAMPortTrace.path p t(entry f rw(RadixSliceForest.operand_words(w+5)os)o)d d(output f rw(RadixCatalogSeed.tokens os rw)o) /\ d<=120*(q+1)*(w+5).
Proof. intros Parse B0 q w os f rw Values;apply prepared;auto.
 - pose proof(RadixOperands.file_operand_budget lib)as Pool;pose proof(CompactRecords.parse_storage _ _ Parse)as Raw;unfold RecordCodec.records in Raw;rewrite length_map,length_seq in Raw;unfold os,q;assert(length ws/4<=length ws)by(apply Nat.Div0.div_le_upper_bound;lia);lia.
 - pose proof(@RadixCatalogCost.catalog_labels_fit _ _ w Parse (@RAMPreparedFile.payloads_fit ws w Values))as Codes;unfold os;eapply Forall_impl;[|exact Codes];intros a Bound;eapply Nat.lt_le_trans;[exact Bound|apply Nat.pow_le_mono_r;lia]. Qed.
End Host.
Print Assumptions prepared.
Print Assumptions serial.
