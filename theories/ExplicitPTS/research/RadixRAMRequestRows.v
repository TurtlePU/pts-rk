From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests ParallelJudgments.
From PTSrk.ExplicitPTS.research Require Import RadixRAMLocal.
From PTSrk.ExplicitPTS.research Require RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I RadixRAMLocal ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition sized w(bs:list bool):=length bs<=S w/\(number bs<2^w->length bs=w).
Lemma sized_field {A:Set} w rs t p k l(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->number k=p->S p<2^w->
 exists y d,W.path pos table(state(store t)(word k)(program l o))d d(state(store t)(word y)o)/\
 sized w y/\number y=address(map I.decoded rs)p l/\d<=40*w+64.
Proof.
 intros M U L V Bound;set(rest:=if down l then node(child_l(RadixRAMChild.Do RadixRAMChild.Successor))[o]else o).
 destruct(@RadixRAMChild.child_address unit w rs t p k(offset l)(var tt) M U L V Bound)as[y[d[P[Len[N C]]]]].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>rest)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[RadixRAMChild.state RadixRAMChild.at_child graft place rename sub_graph sub_term map]in Run;rewrite !sub_word,!sub_store,jump_sub in Run.
 assert(O:offset l<=3)by(destruct l;cbn[offset];lia).
 unfold program,address;fold rest;unfold rest in Run|-*;destruct(down l)eqn:Down.
 - destruct(@increment_path A t y o)as[a[Next Cost]];exists(increment y),(d+a);split;[eapply W.link;eassumption|split;[split;[pose proof(increment_length y);lia|intros Fits;rewrite increment_value in Fits;pose proof(RadixRAMBuild.inc_length y);assert(Le:length(increment y)<=w)by(apply S.F.increment_fits;lia);lia]|split;[now rewrite increment_value,N|nia]]].
 - exists y,d;split;[exact Run|split;[unfold sized;lia|split;[exact N|nia]]].
Qed.
Theorem sized_fields {A:Set} w rs t p k ls(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->number k=p->S p<2^w->
 exists ws d,W.path pos table(each(schedule ls)(store t)(word k)o)d d(packed(store t)(fields ws)o)/\
 Forall(sized w)ws/\map number ws=map(address(map I.decoded rs)p)ls/\d<=length ls*(42*w+69)+w+3.
Proof.
 intros M U L V Bound;revert o;induction ls as[|l ls IH];intro o.
 - exists[],(1+((1+length k)+1));split;[|split;[constructor|split;[reflexivity|cbn[length Nat.mul];lia]]].
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity].
 - destruct(@sized_field A w rs t p k l(node(New Collected)[word k;schedule ls;o]) M U L V Bound)as(y&d&P&Wy&N&C).
   destruct(IH(node(New Prepend)[word y;o]))as(ys&a&Q&Ws&Es&Cost);exists(y::ys),(1+((1+2*length k)+(1+(d+(1+(a+1))))));split.
   + eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link with(h:=state(store t)(word k)(program l(node(New Collected)[word k;schedule ls;o])));[apply W.one,W.firing;destruct l;reflexivity|].
     eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|apply W.one,W.firing;reflexivity].
   + split;[now constructor|split;[cbn[map];now rewrite N,Es|cbn[length Nat.mul];lia]].
Qed.
Theorem sized_site {A:Set} w rs t k s a e(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 nth_error rs(number k)=Some((s,a),e)->length rs<2^w->
 exists ws d,W.path pos table(state(store t)(word k)(node(New Inspect)[o]))d d(facts(classify(S.F.tag_of s))t a ws o)/\
 Forall(sized w)ws/\length ws=length(ops(classify(S.F.tag_of s)))/\(forall D,decode(map I.decoded rs)D(classify(S.F.tag_of s))(number a)(map number ws)=at_node(map I.decoded rs)D(number k))/\d<=310*w+510.
Proof.
 intros M U L At Bound;assert(Po:number k<length rs)by(apply nth_error_Some;congruence).
 pose proof(proj1(Forall_forall _ _) U _ (nth_error_In _ _ At))as[La Le];cbn in La,Le.
 set(h:=classify(S.F.tag_of s));destruct(@sized_fields A w rs t (number k) k(ops h)(node(New(Close h))[word a;o]) M U L eq_refl ltac:(lia))as(ws&f&Do&Wf&Fs&Cost).
 destruct(@read_at A w k t rs(node(New InspectRead)[word k;o]) M U L)as[d[Read C]];rewrite At,val_view in Read.
 exists ws,(1+((1+2*length k)+(1+(d+(1+(1+((1+length e)+(1+(f+1)))))))));split.
 - eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Read|].
   do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply erase|];eapply W.link;[apply begin_step|].
   eapply W.link;[exact Do|apply W.one,W.firing;reflexivity].
 - split;[exact Wf|split;[pose proof(f_equal (@length nat) Fs)as Z;now rewrite !length_map in Z|]];split;[intro D;rewrite Fs;exact(@fields_exact rs D(number k)s a e At)|].
   assert(P:length(ops h)<=7)by(destruct h;cbn;lia);nia.
Qed.
Print Assumptions sized_site.
