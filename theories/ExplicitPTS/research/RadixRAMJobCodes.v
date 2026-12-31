From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMPlacement CompactMachine CompactScope CompactRecords RAMFrameLanes RecordRequests ParallelJudgments.
From PTSrk.ExplicitPTS.research Require Import RadixRAMLocal RadixRAMRequestRows.
From PTSrk.ExplicitPTS.research Require RadixRAMRequestFlow RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I RadixRAMLocal ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma fields_at {A:Set} w rs t k s a e(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 nth_error rs(number k)=Some((s,a),e)->length rs<2^w->
 exists ws d,W.path pos table(state(store t)(word k)(node(New Inspect)[o]))d d(facts(classify(S.F.tag_of s))t a ws o)/\
 Forall(sized w)ws/\map number ws=map(address(map I.decoded rs)(number k))(ops(classify(S.F.tag_of s)))/\d<=310*w+510.
Proof.
 intros M U L At Bound;assert(Po:number k<length rs)by(apply nth_error_Some;congruence).
 pose proof(proj1(Forall_forall _ _) U _ (nth_error_In _ _ At))as[La Le];cbn in La,Le.
 set(h:=classify(S.F.tag_of s));destruct(@sized_fields A w rs t (number k) k(ops h)(node(New(Close h))[word a;o]) M U L eq_refl ltac:(lia))as(ws&f&Do&Wf&Fs&Cost).
 destruct(@read_at A w k t rs(node(New InspectRead)[word k;o]) M U L)as[d[Read C]];rewrite At,val_view in Read.
 exists ws,(1+((1+2*length k)+(1+(d+(1+(1+((1+length e)+(1+(f+1)))))))));split.
 - eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Read|].
   do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply erase|];eapply W.link;[apply begin_step|].
   eapply W.link;[exact Do|apply W.one,W.firing;reflexivity].
 - split;[exact Wf|split;[exact Fs|]].
   assert(P:length(ops h)<=7)by(destruct h;cbn;lia);nia.
Qed.
Import RadixRAMRequests RadixRAMRequestFlow.
Definition native xs p:=let a:=child xs p in match tag_at xs p with
 |Some eLam=>[sort(a 0);inline(a 2)(a 1)]
 |Some eApp=>[virtual(a 2)(a 0)(a 1);inline(a 3)(a 0)]
 |Some eCast=>[sort(a 1);inline(a 0)(child xs(a 2)0);equal(a 1)(child xs(a 3)0);paths(a 2)(a 3)]
 |Some(Framing.eUse j)=>[shared p j(a 0)]|Some Framing.entry=>[inline(a 1)(a 2)]|_=>[]end.
Lemma semantics xs D p:map(interpret xs D)(native xs p)=at_node xs D p.
Proof. unfold native,at_node;destruct(tag_at xs p)as[v|];[destruct v|];try reflexivity;cbn[map interpret];destruct(is_pi _ _);reflexivity. Qed.
Lemma meanings xs D ps:map(interpret xs D)(flat_map(native xs)ps)=flat_map(at_node xs D)ps.
Proof. induction ps;[reflexivity|cbn[flat_map];now rewrite map_app,semantics,IHps]. Qed.
Lemma row_map {A B:Type}(f:A->B) k owner arg fs:map(map_job f)(row_jobs k owner arg fs)=row_jobs k(f owner)(f arg)(map f fs).
Proof. destruct k;destruct fs as[|a0[|a1[|a2[|a3[|a4[|a5[|a6[|a7 more]]]]]]]];reflexivity. Qed.
Lemma shape (rs:list I.entry) p s a e:nth_error rs p=Some((s,a),e)->
 let xs:=map I.decoded rs in let k:=RadixRAMLocal.classify(S.F.tag_of s)in
 row_jobs k p(number a)(map(RadixRAMLocal.address xs p)(RadixRAMLocal.ops k))=native xs p.
Proof. intro H;unfold native,tag_at;rewrite(nth_error_map I.decoded p rs),H;cbn[I.decoded option_map Framing.code fst snd];unfold S.scope_tag;cbn[fst snd].
 destruct(S.F.tag_of s);cbn[load_arg];try destruct(number a=?0);reflexivity. Qed.
Lemma read_site {A:Set} w rs raw p rest acc(o:term label A):RadixRAMBuild.registered w rs raw->Forall(I.uniform w)rs->length rs<2^w->length p=w->number p<length rs->
 exists jobs n,W.path pos table(walk(store raw)(indices(p::rest))acc o)n n(walk(store raw)(indices rest)(queue jobs acc)o)/\
 map(map_job number)jobs=native(map I.decoded rs)(number p)/\Forall(valid_job w)jobs/\n<=315*w+540.
Proof. intros M U Size W0 P0;destruct(nth_error rs(number p))as[[[s a]e]|]eqn:Atp;[|apply nth_error_None in Atp;lia].
 pose proof(proj1(Forall_forall _ _)U _ (nth_error_In _ _ Atp))as[Wa We];cbn in Wa,We.
 set(k:=RadixRAMLocal.classify(S.F.tag_of s));set(ret:=node(New At)[word p;indices rest;acc;o]).
 destruct(@fields_at unit w rs raw p s a e(var tt)M U W0 Atp Size)as(fs&i&Read&Widths&Fields&Cost).
 assert(Len:length fs=length(RadixRAMLocal.ops k))by(pose proof(f_equal (@length nat)Fields)as E;now rewrite !length_map in E).
 pose proof(@W.transferred _ _ _ _ loc(fun _:unit=>ret)RadixRAMLocal.pos pos RadixRAMLocal.table table(fun _=>eq_refl)loc_rules _ _ _ _ Read)as G.
 cbn[RadixRAMLocal.state RadixRAMLocal.facts graft place rename sub_graph sub_term map]in G;rewrite !loc_store,!loc_word,loc_fields in G;fold k in G,Fields.
 set(jobs:=row_jobs k p a fs);pose proof(@collect A k(store raw)p a fs(indices rest)acc o Len)as C;fold jobs in C.
 assert(Finish:exists j,W.path pos table(act(next k p a fs(store raw)(indices rest)acc o))j j(walk(store raw)(indices rest)(queue jobs acc)o)/\j<=2*w+4).
 { unfold jobs;destruct k;try solve[exists((2+length p)+(2+length a));split;[eapply W.link;[apply dispose|apply dispose]|lia]];exists 0;split;[constructor|lia]. }
 destruct Finish as[j[Done0 J]];exists jobs,(1+((1+2*length p)+(1+(i+((length fs+3)+j)))));split.
 - unfold walk at 1;rewrite site_cons;eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact G|];eapply W.link;[exact C|exact Done0].
 - split;[unfold jobs;rewrite row_map,Fields;exact(@shape rs(number p)s a e Atp)|split;[now apply checked_jobs|assert(length(RadixRAMLocal.ops k)<=7)by(destruct k;cbn;lia);lia]]. Qed.
Lemma read_sites {A:Set} w rs raw ps:RadixRAMBuild.registered w rs raw->Forall(I.uniform w)rs->length rs<2^w->
 Forall(fun k=>length k=w/\number k<length rs)ps->forall acc(o:term label A),exists jobs n,W.path pos table(walk(store raw)(indices ps)acc o)n n(finished(store raw)(queue jobs acc)o)/\
 map(map_job number)jobs=flat_map(native(map I.decoded rs))(rev(map number ps))/\
 Forall(valid_job w)jobs/\n<=length ps*(315*w+540)+1.
Proof. intros M U Size Keys;induction Keys as[|p ps[Wp P0]Ps IH];intros acc o.
 - exists[],1;split;[apply W.one,W.firing;reflexivity|split;[reflexivity|split;[constructor|cbn;lia]]].
 - destruct(@read_site A w rs raw p ps acc o M U Size Wp P0)as(jobs&i&Step&Law&Widths&Cost).
   destruct(IH(queue jobs acc)o)as(tail&j&Go&TL&WT&Ct);exists(tail++jobs),(i+j);split;[rewrite append_queue;eapply W.link;eassumption|split].
   + cbn[map rev];rewrite map_app,TL,Law,flat_map_app;cbn[flat_map];now rewrite app_nil_r.
   + split;[now apply Forall_app|cbn[length];nia]. Qed.
Theorem compact_codes {A:Set} w rs raw f ps c src env h hd marker a(o:term RadixRAMRequests.label A):RadixRAMBuild.registered w rs raw->Forall(I.uniform w)rs->length rs<2^w->
 placed(map I.decoded rs)0(library_node f)->domain_keys w(map I.decoded rs)f ps->
 exists jobs n,W.path RadixRAMRequests.pos RadixRAMRequests.table(saved false(RadixRAMRequests.store raw)c src(RadixRAMRequests.indices ps)env h hd marker a o)n n(output(RadixRAMRequests.store raw)jobs(assets false c src env h hd marker a)o)/\
 map(RadixRAMRequests.map_job number)jobs=flat_map(native(map I.decoded rs))(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan(map I.decoded rs)0 f))/\
 Forall(RadixRAMRequests.valid_job w)jobs/\n<=(length rs+1)*(316*w+545).
Proof. intros M U Size X Keys;set(z:=assets false c src env h hd marker a);destruct(@read_sites A w rs raw ps M U Size(@read_keys w rs f ps X Keys)(node(RadixRAMRequests.New RadixRAMRequests.Nil)[])(node(RadixRAMRequests.New RadixRAMRequests.Return)[z;o]))as(jobs&i&Go&Law&Widths&Cost).
 exists jobs,(1+(i+1));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Go|apply W.one,W.firing;reflexivity]|split;[rewrite Law,(proj2 Keys),RadixRAMObligationSites.positions,rev_involutive;reflexivity|split;[exact Widths|pose proof(@key_count w rs f ps X Keys);nia]]]. Qed.
Print Assumptions compact_codes.
