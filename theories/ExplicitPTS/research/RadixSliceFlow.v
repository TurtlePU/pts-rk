From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector PRAMNames Intervals ClosedTarget CompactRecords CompactScope RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixSliceHost.
From PTSrk.ExplicitPTS.research Require RadixSliceRun RadixSliceForest RadixPositionFlow RadixArgumentSites.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.


Definition lift {A:Set}(o:term label A)(t:term RadixSliceRows.label unit):=sub_term(fun _:unit=>o)(rename inst t).
Definition word {A:Set} k bs:=rename Old(@RadixPositionScan.word A k bs).
Lemma lifted_word {A:Set}(o:term label A)bs:lift o(RadixSliceRun.word bs)=word RadixPositionPorts.Span bs.
Proof. induction bs;[reflexivity|change(data(AbsoluteBit a)[lift o(RadixSliceRun.word bs)]=data(AbsoluteBit a)[word RadixPositionPorts.Span bs]);now rewrite IHbs]. Qed.
Lemma lifted_bytes {A:Set}(o:term label A)bs:lift o(RadixSliceRun.bytes bs)=word RadixPositionPorts.Dir bs.
Proof. induction bs;[reflexivity|change(data(TokenBit a)[lift o(RadixSliceRun.bytes bs)]=data(TokenBit a)[word RadixPositionPorts.Dir bs]);now rewrite IHbs]. Qed.
Definition old_words {A:Set} w ts:=rename Old(rename RadixPositionPorts.Old(@RadixPositionFlow.D.old A w ts)).
Lemma lifted_words {A:Set}(o:term label A)w ts:let f:=S(S w) in
 lift o(RadixSliceRun.words(map(fun z=>digits f(token_word z))ts))=old_words w ts.
Proof. intro f;induction ts;[reflexivity|change(data WordCons[lift o(RadixSliceRun.bytes(digits f(token_word a)));lift o(RadixSliceRun.words(map(fun z=>digits f(token_word z))ts))]=
 data WordCons[rename Old(RadixPositionFlow.original(RadixArgumentFlow.bytes(digits f(token_word a))));old_words w ts]);rewrite lifted_bytes,RadixPositionFlow.dir_word,IHts;reflexivity]. Qed.
Lemma lifted_ids {A:Set}(o:term label A)f rs sites:
 lift o(RadixSliceRun.ids(map RadixSliceRun.id(map(RadixSliceForest.item f(RadixClassGroups.name f rs))sites)))=rename Old(RadixPositionScan.ids(map(RadixPositionTable.at_pos f rs)sites)).
Proof. induction sites as[|[t i]ss IH];[reflexivity|change(data IDCell[lift o(RadixSliceRun.word(RadixClassGroups.name f rs t));lift o(RadixSliceRun.ids(map RadixSliceRun.id(map(RadixSliceForest.item f(RadixClassGroups.name f rs))ss)))]=
 data IDCell[word RadixPositionPorts.Span(RadixClassGroups.name f rs t);rename Old(RadixPositionScan.ids(map(RadixPositionTable.at_pos f rs)ss))]);now rewrite lifted_word,IH]. Qed.
Lemma lifted_spans {A:Set}(o:term label A)f rs sites:
 lift o(RadixSliceRun.spans f(map RadixSliceRun.coords(map(RadixSliceForest.item f(RadixClassGroups.name f rs))sites)))=rename Old(RadixPositionScan.spans(map(RadixPositionTable.at_pos f rs)sites)).
Proof. induction sites as[|[t i]ss IH];[reflexivity|change(data SpanCell[lift o(RadixSliceRun.word(digits f i));lift o(RadixSliceRun.word(digits f(i+ClosedTarget.size t)));
 lift o(RadixSliceRun.spans f(map RadixSliceRun.coords(map(RadixSliceForest.item f(RadixClassGroups.name f rs))ss)))]=
 data SpanCell[word RadixPositionPorts.Span(digits f i);word RadixPositionPorts.Span(digits f(i+ClosedTarget.size t));rename Old(RadixPositionScan.spans(map(RadixPositionTable.at_pos f rs)ss))]);now rewrite !lifted_word,IH]. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Lemma copies {A:Set} bs:forall(o:term label A),RadixBackendWire.path pos table(equation(word RadixPositionPorts.Dir bs)(c Copies[o]))(1+2*length bs)(1+2*length bs)
 (equation(c Triple[word RadixPositionPorts.Dir bs;word RadixPositionPorts.Span(bs++[false;false]);word RadixPositionPorts.Span(bs++[false;false])])o).
Proof. induction bs as[|b bs IH];intro o;[fire|];replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn;lia);step1;eapply RadixBackendWire.link;[apply IH|fire]. Qed.
Lemma strict_count lib:forall p a,RadixArgumentLayout.total(RadixArgumentLayout.roots lib p a)<2*RadixArgumentLayout.lib_size lib+RadixArgumentLayout.total a.
Proof. induction lib;intros p a;[cbn[RadixArgumentLayout.roots];unfold RadixArgumentLayout.lib_size;cbn;lia|].
 cbn[RadixArgumentLayout.roots];change(RadixArgumentLayout.total(RadixArgumentLayout.main proof(S p+RadixArgumentLayout.lib_size lib)::RadixArgumentLayout.side proof(S p+RadixArgumentLayout.lib_size lib)(RadixArgumentLayout.roots lib(S p)a)))with
 (RadixArgumentLayout.tokens(RadixArgumentLayout.main proof(S p+RadixArgumentLayout.lib_size lib))+RadixArgumentLayout.total(RadixArgumentLayout.side proof(S p+RadixArgumentLayout.lib_size lib)(RadixArgumentLayout.roots lib(S p)a)));
 pose proof(RadixArgumentLayout.code_budget proof(S p+RadixArgumentLayout.lib_size lib)(RadixArgumentLayout.roots lib(S p)a));specialize(IHlib(S p)a);
 unfold RadixArgumentLayout.lib_size,RadixArgumentLayout.proof_size in *;cbn[CompactRecords.library_node CompactRecords.nodes]in *;lia. Qed.
Definition es lib:=map RadixArgumentLayout.term(RadixJointInput.args lib).
Definition os:=RadixOperands.file_operands.
Lemma prefix_size lib:RadixCatalog.operands_size(es lib)=RadixArgumentLayout.total(RadixJointInput.args lib).
Proof. rewrite <-RadixCatalog.flat_prefix_length,<-RadixArgumentLayout.text_length;unfold es,RadixArgumentLayout.text;rewrite flat_map_concat_map,map_map,<-flat_map_concat_map;reflexivity. Qed.
Definition packed {A:Set} w lib mode m rs rr(h bank o:term RadixJointNameHost.J.label A):=
 let f:=S(S w)in let ts:=RadixJointBounds.forest lib in let cv:=RadixPositionFlow.trans(RadixPositionFlow.D.fields w lib mode h bank o)in
 c Stored(map(rename Old)[RadixPositionScan.store(RadixPositionTable.origin_db w lib);RadixPositionScan.directory w(RadixJointInput.positions lib);RadixPositionScan.store(RadixPositionTable.position_db f rs ts);RadixPositionScan.flags(RadixPositionTable.rows f rs ts);
 cv(RadixSpanBank.store m);cv(RadixPositionPorts.V.words rr);cv(RadixPositionPorts.V.word(digits f 0));cv(RadixPositionPorts.V.words(map(fun z=>digits f(snd z+ClosedTarget.size(fst z)))(RadixCatalog.located 0 ts)));
 RadixPositionFlow.original(RadixArgumentFlow.bytes(digits w(RadixArgumentLayout.lib_size lib)));RadixPositionFlow.original(RadixJointInput.preserved mode h bank o)]).
Definition keep0 {A:Set} w lib mode m rs rr(h bank o:term RadixJointNameHost.J.label A):=c Keep[word RadixPositionPorts.Dir(digits w(RadixArgumentLayout.total(RadixJointInput.args lib)));packed w lib mode m rs rr h bank o].
Definition output {A:Set} w lib mode m rs rr(h bank o:term RadixJointNameHost.J.label A):=let f:=S(S w)in let a:=RadixArgumentLayout.total(RadixJointInput.args lib)in
 graft inst(fun _:unit=>keep0 w lib mode m rs rr h bank o)(RadixSliceRun.out f a(RadixSliceForest.result f(RadixClassGroups.name f rs)a(os lib))(var tt)).
Theorem segment {A:Set} w lib mode m rs rr ids(h bank o:term RadixJointNameHost.J.label A):let f:=S(S w)in let ts:=RadixJointBounds.forest lib in
 2*RadixArgumentLayout.lib_size lib<=2^w->RadixInternKeys.valid f m rs->
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 exists d,RadixBackendWire.path pos table(place Old(RadixPositionFlow.output w lib mode m rs rr h bank o))d d(output w lib mode m rs rr h bank o) /\
 d<=(7*f+15)*length(RadixJointInput.tokens lib)+2*w+8.
Proof. intros f ts Space Good Names;set(a:=RadixArgumentLayout.total(RadixJointInput.args lib));set(name:=RadixClassGroups.name f rs);set(hold:=keep0 w lib mode m rs rr h bank o).
 assert(Count:a<2^w)by(pose proof(strict_count lib 0 [])as K;change(a<2*RadixArgumentLayout.lib_size lib+0)in K;lia).
 assert(Len:RadixCatalog.operands_size ts=length(RadixJointInput.tokens lib))by(unfold ts;rewrite <-RadixCatalog.flat_prefix_length,RadixJointBounds.forest_text;reflexivity).
 assert(Cap:RadixCatalog.operands_size ts<2^f)by(rewrite Len;apply RadixJointBounds.token_space,Space).
 destruct(@RadixPositionFlow.aligned f m rs ts ids Good Names)as[_[_[_ Full]]].
 assert(Widths:Forall(fun z=>length(name(fst z))=f)(RadixSpanBank.sites 0 ts)).
 { unfold RadixPositionTable.rows in Full;rewrite Forall_map in Full;eapply Forall_impl;[|exact Full];intros[t i][_[_ N]];exact N. }
 destruct(@RadixSliceForest.segment unit f name(es lib)(os lib)(var tt)Cap Widths)as[d[Run C0]].
 rewrite prefix_size in Run;fold a in Run;change(es lib++os lib++[AdaptiveMarker.marker])with ts in Run,C0.
 pose proof(@transfer _ unit A inst (fun _=>hold)RadixSliceRows.pos RadixSliceRows.table polarity row_hit _ _ _ _ Run)as Go.
 exists(1+((1+2*w)+(1+d)));split;[|rewrite Len in C0;lia].
 set(xs:=RadixSliceForest.forest f name ts 0).
 lazymatch type of Go with RadixBackendWire.path _ _ _ _ _ ?finish=>change (RadixBackendWire.path pos table
 (equation(lift hold(RadixSliceRun.ids(map RadixSliceRun.id xs)))(r(RadixSliceRows.C RadixSliceRows.Walk)[lift hold(RadixSliceRun.spans f(map RadixSliceRun.coords xs));lift hold(RadixSliceRun.words(map RadixSliceRun.token xs));
 lift hold(RadixSliceRun.word(digits f a));lift hold(RadixSliceRun.word(digits f a));r(RadixSliceRows.C RadixSliceRows.Empty)[];r(RadixSliceRows.C RadixSliceRows.Empty)[];data WordNil[];hold])) d d finish)in Go end.
 unfold xs in Go;rewrite RadixSliceForest.forest_words in Go;pose proof(@lifted_words A hold w(flat_map prefix ts))as Words;cbn zeta in Words;fold f in Words;rewrite Words,RadixSliceForest.flatten in Go;unfold name in Go;rewrite lifted_ids,lifted_spans,!lifted_word in Go.
 fold(RadixPositionTable.rows f rs ts)in Go;change(flat_map prefix ts)with(RadixPositionFlow.D.F.text ts)in Go.
 set(kont:=c Boot[rename Old(RadixPositionScan.ids(RadixPositionTable.rows f rs ts));rename Old(RadixPositionScan.spans(RadixPositionTable.rows f rs ts));old_words w(RadixPositionFlow.D.F.text ts);packed w lib mode m rs rr h bank o]).
 pose proof(@copies A(digits w a)kont)as Copy;rewrite digits_length,RadixPositionTable.numeric_pad in Copy by exact Count.
 assert(First:RadixBackendWire.path pos table(place Old(RadixPositionFlow.output w lib mode m rs rr h bank o))1 1
 (equation(rename Old(RadixPositionFlow.original(RadixArgumentFlow.bytes(digits w a))))(c Copies[kont])))by fire.
 rewrite RadixPositionFlow.dir_word in First;eapply RadixBackendWire.link;[exact First|].
 eapply RadixBackendWire.link;[exact Copy|];eapply RadixBackendWire.step with(v:=1)(n:=d)(w:=d);[apply RadixBackendWire.firing;reflexivity|exact Go].
Qed.
Print Assumptions segment.
Theorem joint {A:Set} w src mode pt lib(h bank o:term RadixJointNameHost.J.label A):RadixBackendSyntax.represents pt(CompactRecords.library_node lib)->
 RadixBackendSyntax.width_ok src pt->scoped_file lib=true->src<w->2<=w->2*RadixArgumentLayout.lib_size lib<=2^w->
 let ts:=RadixJointBounds.forest lib in let f:=S(S w)in exists m rs rr ids d,
 RadixInternKeys.valid f m rs /\ Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids /\
 RadixBackendWire.path pos table(place Old(place RadixPositionPorts.Old(place RadixDepthHost.Base(place RadixJointNameHost.Input(RadixJointInput.input w mode pt h bank o)))))
 d d(output w lib mode m rs rr h bank o) /\
 d<=5*agents pt+(33*w+src+74)*RadixArgumentLayout.lib_size lib+12*w+37+(52*f+79+4*w+17)*length(RadixJointInput.tokens lib)+2*f+21.
Proof. intros Rep Width Scoped SW Two Space ts f;destruct(@RadixPositionFlow.joint A w src mode pt lib h bank o Rep Width Scoped SW Two Space)
 as(m&rs&rr&ids&d&Good&Roots&All&Exact&Run&C0);destruct(@segment A w lib mode m rs rr ids h bank o Space Good All)as[e[Go C1]].
 pose proof(@transfer _ A A Old (@var label A)RadixPositionPorts.pos RadixPositionPorts.table (fun _=>eq_refl)front_hit _ _ _ _ Run)as First.
 unfold graft in First;rewrite !graph_id in First;exists m,rs,rr,ids,(d+e);split;[exact Good|];split;[exact Roots|];split;[exact All|];
 split;[eapply RadixBackendWire.link;[exact First|exact Go]|fold f in C0,C1;nia].
Qed.
Print Assumptions joint.
