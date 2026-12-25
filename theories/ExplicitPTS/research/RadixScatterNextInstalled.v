From PTSrk.ExplicitPTS.research Require RadixGuarded.
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion Serial RecordCodec CompactRecords RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require Import RadixScatterNextMaster.
From PTSrk.ExplicitPTS.research Require RadixScatterNextTrailInstall RadixScatterNextFinish RadixScatterNextMasterJob RadixScatterNextSchedule RadixScatterNextParallel RadixLevelDriver RadixLevelGather RadixStoredLevel RadixCatalogCost RadixCatalog RadixScatterNextInputs RadixOperands.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module F:=RadixScatterNextFinish. Module J:=RadixScatterNextMasterJob. Module P:=RadixScatterNextParallel. Module S:=RadixScatterNextSchedule. Module G:=RadixScatterNextTrailInstall.
Lemma closed_object {R T X Y:Set}(i:R->T)(family:forall A:Set,term R A)
 (coherent:forall (A B:Set)(k:A->term R B),sub_term k(family A)=family B)(f:X->term T Y):
 sub_term f(rename i(family X))=rename i(family Y).
Proof. set(x:=fun v:Empty_set=>match v return term R X with end);set(y:=fun v:Empty_set=>match v return term R Y with end).
 rewrite <-(coherent _ _ x),<-(coherent _ _ y),!rewire,term_comp;apply sub_ext;intros []. Qed.
Lemma sub_program {X Y:Set}(k:X->term symbol Y)aw rw bs:sub_term k(F.native_program aw rw bs)=F.native_program aw rw bs.
Proof. induction bs;[reflexivity|];change(sub_term k(J.more aw rw a(F.native_program aw rw bs))=J.more aw rw a(F.native_program aw rw bs)).
 unfold J.more;cbn[sub_term map];rewrite J.sub_asks,J.sub_fields,IHbs;reflexivity. Qed.
Section Host.
Context {T:Set}(i:symbol->T)(p:T->bool)(t:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (polar:forall s,p(i s)=positive s)(including:forall a b,t(i a)(i b)=option_map(place i)(table a b)).
Definition entry {X:Set}f cap vs ww(o:term T X):=equation(rename i(J.source f cap vs ww))(node(i(Old(D.Ctl D.Begin)))[node(i(Ctl Begin))[o]]).
Definition result {X:Set}aw rw bs f cap vs ww(o:term T X):=equation(node(i(Ctl Compiled))[rename i(F.native_program aw rw bs);rename i(J.source f cap vs ww)])o.
Theorem level_trail {X:Set} b q ts ww(o:term T X):0<b->RadixCatalog.operands_size ts<=q->length ww=NetBits.width b q->
 let f:=RadixScatterNextInputs.field_for_words q in let n:=Serial.bits b q in let cap:=length(RadixCatalog.catalog_bank ts) in let vs:=RadixCatalog.padded_atlas ts in
 exists d w,P.trail p t(entry f cap vs ww o)d w(result(RadixLevelGather.aw f)(RadixCatalogCost.field_bits b q)(F.batch_list ts f)f cap vs ww o) /\
 d<=(70*100*100)*(b+5)*(n+1) /\w<=(70*100*100)*(b+5)*(n+1)*Nat.log2_up(n+2).
Proof. intros B0 Fit WW f n cap vs;destruct(@F.guarded_levels b q ts ww unit(var tt)B0 Fit WW)as[d[w[Run Cost]]].
 pose proof(@RadixGuarded.install _ _ i positive p table t polar including unit X (fun _=>o)_ _ _ _ Run)as R0.
 unfold F.entry,F.result,graft,S.pkg,c in R0;cbn[place rename sub_graph sub_term map]in R0.
 set(g:=fun _:unit=>o)in R0;fold f n cap vs in R0.
 rewrite (@closed_object _ _ _ _ i (fun A:Set=>@J.source A f cap vs ww)(fun A B k=>@J.sub_source A B k f cap vs ww)g)in R0.
 rewrite (@closed_object _ _ _ _ i (fun A:Set=>@F.native_program (RadixLevelGather.aw f)(RadixCatalogCost.field_bits b q) A(F.batch_list ts f))(fun A B k=>@sub_program A B k _ _ _)g)in R0.
 exists d,w;split;[exact R0|exact Cost]. Qed.
Theorem levels {X:Set} b q ts ww(o:term T X):0<b->RadixCatalog.operands_size ts<=q->length ww=NetBits.width b q->
 let f:=RadixScatterNextInputs.field_for_words q in let n:=Serial.bits b q in let cap:=length(RadixCatalog.catalog_bank ts) in let vs:=RadixCatalog.padded_atlas ts in
 exists d w,path p t(entry f cap vs ww o)d w(result(RadixLevelGather.aw f)(RadixCatalogCost.field_bits b q)(F.batch_list ts f)f cap vs ww o) /\
 d<=(70*100*100)*(b+5)*(n+1) /\w<=(70*100*100)*(b+5)*(n+1)*Nat.log2_up(n+2).
Proof. intros B0 Fit WW f n cap vs;destruct(@level_trail X b q ts ww o B0 Fit WW)as[d[w[R Bounds]]];exists d,w;split;[apply P.actual,R|exact Bounds]. Qed.
Theorem serial {X:Set} b ws lib ww(o:term T X):parse(records ws)=Some lib->0<b->length ww=NetBits.width b(length ws)->
 let q:=length ws in let ts:=RadixOperands.file_operands lib in let f:=RadixScatterNextInputs.field_for_words q in let n:=Serial.bits b q in
 exists d w,path p t(entry f(length(RadixCatalog.catalog_bank ts))(RadixCatalog.padded_atlas ts)ww o)d w
 (result(RadixLevelGather.aw f)(RadixCatalogCost.field_bits b q)(F.batch_list ts f)f(length(RadixCatalog.catalog_bank ts))(RadixCatalog.padded_atlas ts)ww o) /\
 d<=(70*100*100)*(b+5)*(n+1) /\ w<=(70*100*100)*(b+5)*(n+1)*Nat.log2_up(n+2).
Proof. intros Parse B0 WW q ts f n;apply levels;auto;pose proof(RadixOperands.file_operand_budget lib)as F0;pose proof(parse_storage _ _ Parse)as Raw;unfold records in Raw;rewrite length_map,length_seq in Raw;unfold ts,q;assert(length ws/4<=length ws)by(apply Nat.Div0.div_le_upper_bound;lia);lia. Qed.
End Host.
Print Assumptions serial.
