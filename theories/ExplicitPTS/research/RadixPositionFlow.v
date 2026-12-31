From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixPositionPorts.
From PTSrk.ExplicitPTS.research Require RadixPositionScan RadixPositionTable RadixDepthFlow RadixArgumentSites RadixJointNames RadixClassGroups RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module S:=RadixPositionScan. Module R:=RadixPositionTable. Module D:=RadixDepthFlow. Module Q:=RadixJointInput. Module G:=RadixJointBounds. Module L:=RadixArgumentLayout. Module I:=RadixInternKeys.
Module B:=RadixSpanBank. Module C0:=RadixClassGroups.
Definition trans {A:Set}(o:term J.label A)(t:term V.label unit):term label A:=rename Old(D.transport o t).
Lemma word_span {A:Set}(o:term J.label A)bs:trans o(V.word bs)=S.word Span bs.
Proof. induction bs;[reflexivity|change(old(Bit Span a)[trans o(V.word bs)]=old(Bit Span a)[S.word Span bs]);now rewrite IHbs]. Qed.
Lemma span_name {A:Set}(o:term J.label A)xs:trans o(V.words(map R.name xs))=S.ids xs.
Proof. induction xs;[reflexivity|change(old Cons[trans o(V.word(R.name a));trans o(V.words(map R.name xs))]=old Cons[S.word Span(R.name a);S.ids xs]);now rewrite word_span,IHxs]. Qed.
Lemma span_rows {A:Set}(o:term J.label A)xs:trans o(V.ranges(map (@fst _ _)xs))=S.spans xs.
Proof. induction xs as[|[[p e][i z]]xs IH];[reflexivity|change(old Range[trans o(V.word p);trans o(V.word e);trans o(V.ranges(map (@fst _ _)xs))]=old Range[S.word Span p;S.word Span e;S.spans xs]);now rewrite !word_span,IH]. Qed.
Lemma flag_rows {A:Set} xs:rename Old(@D.bs A(map R.closed0 xs))=S.flags xs.
Proof. induction xs;[reflexivity|change(@old A(Flag(R.closed0 a))[rename Old(D.bs(map R.closed0 xs))]=old(Flag(R.closed0 a))[S.flags xs]);now rewrite IHxs]. Qed.
Definition original {A:Set}(t:term J.J.label A):term label A:=rename Old(rename H.Base(rename J.Input t)).
Lemma dir_word {A:Set} bs:original(@RadixArgumentFlow.bytes A bs)=S.word Dir bs.
Proof. induction bs;[reflexivity|change(@old A(Bit Dir a)[original(RadixArgumentFlow.bytes bs)]=old(Bit Dir a)[S.word Dir bs]);now rewrite IHbs]. Qed.
Lemma dir_node {A:Set} w p k ds:@RadixArgumentFlow.directory A w((p,k)::ds)=node(J.J.Scan RadixArgumentRead.Assoc)
 [RadixArgumentFlow.bytes(digits w p);RadixArgumentFlow.bytes(digits w k);RadixArgumentFlow.directory w ds].
Proof. unfold RadixArgumentFlow.directory;cbn [RadixArgumentRead.assoc RadixArgumentRead.c rename map];now rewrite !RadixArgumentFlow.rbytes. Qed.
Lemma directory {A:Set} w ds:original(@RadixArgumentFlow.directory A w ds)=S.directory w ds.
Proof. induction ds as[|[p k]ds IH];[reflexivity|rewrite dir_node;change(@old A DirRow[original(RadixArgumentFlow.bytes(digits w p));original(RadixArgumentFlow.bytes(digits w k));original(RadixArgumentFlow.directory w ds)]=old DirRow[S.word Dir(digits w p);S.word Dir(digits w k);S.directory w ds]);now rewrite !dir_word,IH]. Qed.
Lemma aligned f m rs ts ids:I.valid f m rs->Forall2(I.has rs)(map(fun z=>I.encode f(fst z))(B.sites 0 ts))ids->
 let xs:=R.rows f rs ts in ids=map R.name xs /\map(B.interval_at f)(B.sites 0 ts)=map(@fst _ _)xs /\D.F.bank ts=map R.closed0 xs /\Forall(S.full f)xs.
Proof. intros Good Align xs;assert(A:Forall2(C0.aligned f rs)(B.sites 0 ts)ids).
 { revert ids Align;generalize(B.sites 0 ts)as g;intro g;induction g;intros ids Align;inversion Align;subst;constructor;auto. }
 unfold xs,R.rows;rewrite !map_map;split;[exact(@C0.names_list f m rs _ _ Good A)|];split;[reflexivity|];split.
 - rewrite RadixArgumentSites.flags_forest,<-(@B.site_roots ts 0),map_map;reflexivity.
 - pose proof(@R.site_fits f rs m _ ids Good A)as Sizes;rewrite Forall_map in Sizes|-*;eapply Forall_impl;[|exact Sizes];intros[t i]L0;split;[apply digits_length|split;[apply digits_length|exact L0]].
Qed.
Definition keep0 {A:Set} w lib mode m rs rr(h bank o:term J.J.label A):=let f:=S(S w)in let ts:=G.forest lib in let rows:=R.rows f rs ts in
 let lift:=trans(D.fields w lib mode h bank o)in
 c Saved[S.store(R.position_db f rs ts);S.ids rows;S.spans rows;S.flags rows;rename Old(D.old w(D.F.text ts));
 lift(B.store m);lift(V.words rr);lift(V.word(digits f 0));lift(V.words(map(fun z=>digits f(snd z+ClosedTarget.size(fst z)))(RadixCatalog.located 0 ts)));
 original(RadixArgumentFlow.bytes(digits w(L.lib_size lib)));original(RadixArgumentFlow.bytes(digits w(L.total(Q.args lib))));
 original(Q.preserved mode h bank o)].
Definition output {A:Set} w lib mode m rs rr(h bank o:term J.J.label A):=
 S.ddone w (Q.positions lib)(R.origin_db w lib)(keep0 w lib mode m rs rr h bank o).
Theorem build {A:Set} w lib mode m rs rr ids(h bank o:term J.J.label A):let f:=S(S w)in let ts:=G.forest lib in
 2*L.lib_size lib<=2^w->I.valid f m rs->Forall2(I.has rs)(map(fun z=>I.encode f(fst z))(B.sites 0 ts))ids->
 exists d,W.path pos table(place Old(D.output w lib mode m rr ids h bank o))d d(output w lib mode m rs rr h bank o) /\
 d<=(9*f+16)*length(Q.tokens lib)+(9*w+14)*L.lib_size lib+6.
Proof. intros f ts Cap Valid Names;set(xs:=R.rows f rs ts);destruct(@aligned f m rs ts ids Valid Names)as[Ei[Es[Ez Full]]];fold xs in Ei,Es,Ez,Full.
 assert(Txt:D.F.text ts=Q.tokens lib)by apply G.forest_text;assert(Cap0:length(D.F.text ts)<2^f)by(rewrite Txt;apply G.token_space;exact Cap).
 set(lift:=trans(D.fields w lib mode h bank o)).
 set(carry:=c Carry[rename Old(D.old w(D.F.text ts));lift(B.store m);lift(V.words rr);lift(V.word(digits f 0));
 lift(V.words(map(fun z=>digits f(snd z+ClosedTarget.size(fst z)))(RadixCatalog.located 0 ts)));
 S.directory w(Q.positions lib);original(RadixArgumentFlow.bytes(digits w(L.lib_size lib)));original(RadixArgumentFlow.bytes(digits w(L.total(Q.args lib))));
 original(Q.preserved mode h bank o)]).
 destruct(@S.build A f xs Full(@R.sites_distinct f rs ts Cap0)T.Empty carry (T.empty f)(fun k _=>T.empty_read k))as[d[Zip Cz]].
 destruct(@S.source_directory A w (Q.positions lib)(@R.raw_keys lib w ltac:(lia))T.Empty(keep0 w lib mode m rs rr h bank o)(T.empty w)(fun k _=>T.empty_read k))as[e[Dir Ce]].
 exists(1+(d+(1+e)));split.
 - change(place Old(D.output w lib mode m rr ids h bank o))with
   (equation(node(Old(H.installed(P.C P.Done)))[rename Old(D.old w(D.F.text ts));rename Old(D.bs(D.F.bank ts))])
    (node(Old H.Hold)[lift(B.store m);lift(V.words rr);lift(V.words ids);lift(V.word(digits f 0));
      lift(V.words(map(fun z=>digits f(snd z+ClosedTarget.size(fst z)))(RadixCatalog.located 0 ts)));lift(V.ranges(map(B.interval_at f)(B.sites 0 ts)));
      original(RadixArgumentFlow.directory w(Q.positions lib));original(RadixArgumentFlow.bytes(digits w(L.lib_size lib)));original(RadixArgumentFlow.bytes(digits w(L.total(Q.args lib))));
      original(Q.preserved mode h bank o)])).
   rewrite Ei,Es,Ez;unfold lift;rewrite span_name,span_rows,flag_rows,directory.
   eapply W.step with(v:=1);[apply W.firing;reflexivity|];eapply W.link;[exact Zip|];eapply W.step with(v:=1);[apply W.firing;reflexivity|exact Dir].
 - assert(Ln:length xs=length(Q.tokens lib))by(unfold xs,R.rows;rewrite length_map,R.token_count,Txt;reflexivity);
   pose proof(RadixArgumentSites.position_count lib);nia.
Qed.
Lemma front {A:Set} g d v h:W.path H.pos H.table g d v h->W.path pos table(@place _ _ Old A g)d v(place Old h).
Proof. intro Run;assert(Go:W.path pos table(graft Old(@var label A)g)d v(graft Old(@var label A)h)).
 { induction Run as[g|g u v n w h Hit Path IH];[apply W.idle|]. eapply W.step;[|exact IH];destruct Hit as[x y rhs E];apply W.firing;
 exact(@RadixScatterNextOpen.graft_hit _ _ Old H.pos pos H.table table(fun _=>eq_refl)front_hit A A (@var label A) _ _ _ E). }
 unfold graft in Go;now rewrite !graph_id in Go. Qed.
Theorem joint {A:Set} w src mode pt lib(h bank o:term J.J.label A):RadixBackendSyntax.represents pt(CompactRecords.library_node lib)->
 RadixBackendSyntax.width_ok src pt->scoped_file lib=true->src<w->2<=w->2*L.lib_size lib<=2^w->
 let ts:=G.forest lib in let f:=S(S w)in exists m rs rr ids d,
 I.valid f m rs /\ Forall2(I.has rs)(map(I.encode f)ts)rr /\
 Forall2(I.has rs)(map(fun z=>I.encode f(fst z))(B.sites 0 ts))ids /\
 (forall i j t p u s a b,nth_error(B.sites 0 ts)i=Some(t,p)->nth_error(B.sites 0 ts)j=Some(u,s)->
 nth_error ids i=Some a->nth_error ids j=Some b->(a=b <-> t=u)) /\
 W.path pos table(place Old(place H.Base(place J.Input(Q.input w mode pt h bank o))))d d(output w lib mode m rs rr h bank o) /\
 d<=5*agents pt+(33*w+src+74)*L.lib_size lib+10*w+29+(45*f+64+4*w+17)*length(Q.tokens lib)+2*f+21.
Proof. intros Rep Width Scoped SW Two Space ts f;destruct(@D.joint A w src mode pt lib h bank o Rep Width Scoped SW Two Space)as(m&rs&rr&ids&d&Valid&Roots&All&Exact&Run&C).
 destruct(@build A w lib mode m rs rr ids h bank o Space Valid All)as[e[Go D0]].
 exists m,rs,rr,ids,(d+e);split;[exact Valid|];split;[exact Roots|];split;[exact All|];split;[exact Exact|];split;[eapply W.link;[apply front,Run|exact Go]|fold f in C,D0;nia].
Qed.
Definition reads {A:Set} w lib rs p(o:term label A):=let f:=S(S w)in S.query(digits w p)(R.origin_db w lib)(R.position_db f rs(G.forest lib))o.
Definition returned {A:Set} w lib rs p t(o:term label A):=let f:=S(S w)in S.found(R.origin_db w lib)(R.position_db f rs(G.forest lib))(R.at_pos f rs(t,p))o.
Theorem proof_read {A:Set} w m rs ids lib p code(o:term label A):let f:=S(S w)in let sites:=B.sites 0(G.forest lib)in
 scoped_file lib=true->2*L.lib_size lib<=2^w->I.valid f m rs->Forall2(I.has rs)(map(fun z=>I.encode f(fst z))sites)ids->In(p,code)(L.records lib 0)->
 exists k d,In(p,k)(Q.positions lib)/\
 let t:=AdaptiveMarker.embed(RecordRequests.erase code) in
 W.path pos table(reads w lib rs p o)d d(returned w lib rs k t o) /\
 (R.closed0(R.at_pos f rs(t,k))=true <->ClosedTarget.closed 0(RecordRequests.erase code)) /\d<=3*w+11*f+20.
Proof. intros f sites Sc Space Good All Occ;destruct(@R.argument f rs w lib p code eq_refl Sc Occ Space)as[k[At[Origin[Spot Closed]]]];
 set(t:=AdaptiveMarker.embed(RecordRequests.erase code))in *;set(x:=R.at_pos f rs(t,k))in *.
 assert(O:T.fits w(R.origin_db w lib)).
 { unfold R.origin_db;rewrite R.raw_as_fill;apply R.fill_keeps;[rewrite Forall_map;apply Forall_forall;intros;apply digits_length|constructor]. }
 assert(Typed:T.fits f(R.position_db f rs(G.forest lib)))by(apply R.fill_keeps;[apply R.site_width|constructor]).
 assert(K:length(R.start x)=f)by apply digits_length;assert(E:length(R.finish x)=f)by apply digits_length.
 destruct(@R.raw_token lib p code Sc Occ)as[j[E0 Site]];assert(j=k)by(eapply RadixArgumentSites.function_rows;[exact(RadixArgumentSites.unique_source lib)|exact E0|exact At]);subst j.
 destruct(@aligned f m rs(G.forest lib)ids Good All)as[_[_[_ Sizes]]].
 assert(X:In x(R.rows f rs(G.forest lib)))by(apply in_map;eapply nth_error_In;exact Site).
 destruct(proj1(Forall_forall _ _)Sizes x X)as[_[_ Nm]].
 destruct(@S.argument_read A(digits w p)(R.origin_db w lib)(R.position_db f rs(G.forest lib))x o ltac:(now rewrite digits_length)ltac:(now rewrite K)Origin Spot)as[d[Run C]].
 exists k,d;split;[exact At|];cbv zeta;split;[exact Run|split;[exact Closed|rewrite digits_length,K,E,Nm in C;lia]].
Qed.
Print Assumptions proof_read.
Print Assumptions joint.
