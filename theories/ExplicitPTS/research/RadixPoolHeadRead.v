From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec CompactRecords ClosedTarget CompactViews CompactScope CompactMachine ParallelJudgments RAMInput RAMDeclarations RAMFileLayout RAMFrameLanes RAMPlacement NetWords NetBits NetAdd NetVector NetALU RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordRequests.
From PTSrk.ExplicitPTS.research Require Import RadixPoolHeadRules RadixPoolHeadSteps RadixPoolHeadFlow.
From PTSrk.ExplicitPTS.research Require RadixPoolHeadFacts RadixPoolTyped RadixPoolAssignment RadixPoolSteps RadixPoolQuery RadixPoolBank RadixPoolDirectory RadixPositionTable RadixJointBounds RadixJointInput RadixRAMPaths RadixRAMChild RadixRAMBuild RadixRAMStatements RadixBackendIndexed.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition package {U:Set} pool origin slots(o:term label U):=cmd Cargo[mem pool;mem origin;mem slots;o].
Definition facts_head {U:Set} rawdb n id p pool origin slots(tail o:term label U):=equation(raw(RadixRAMStatements.Old(RadixRAMScopeRun.New(RadixRAMScopeRun.FPlain RadixRAMProof.Use)))[word p;word id;tail])(cmd Start[mem rawdb;word n;mem pool;mem origin;mem slots;o]).
Definition finish {U:Set} rawdb n pool origin slots b d e(tail o:term label U):=equation(l(RadixPoolHost.Evidence(RadixPositionTable.closed0 e))[mem pool;mem origin;mem slots;word b;word b;word d;word d;word(RadixPositionTable.start e);word(RadixPositionTable.name e);word(RadixPositionTable.finish e)])(cmd Keep[mem rawdb;word n;cmd Save[tail;o]]).
Lemma word_pool {X Y:Set}(f:X->term label Y)k:sub_term f(rename left(@RadixPoolQuery.key X k))=word k.
Proof. induction k as[|a k IH];[reflexivity|change(node(left(RadixPoolRawHost.pl(RadixRAMTrie.hd(Digit a))))[sub_term f(rename left(RadixPoolQuery.key k))]=node(left(RadixPoolRawHost.pl(RadixRAMTrie.hd(Digit a))))[word k]);now rewrite IH]. Qed.
Lemma mem_pool {X Y:Set}(f:X->term label Y)t:sub_term f(rename left(@RadixPoolSteps.mstore X t))=mem t.
Proof. induction t as[|[[s a]e]|l L r R];[reflexivity| |].
 - change(mm RadixRAMTrie.Tip[mm(RadixRAMTrie.Value s)[sub_term f(rename left(RadixPoolQuery.key a));sub_term f(rename left(RadixPoolQuery.key e))]]=mm RadixRAMTrie.Tip[mm(RadixRAMTrie.Value s)[word a;word e]]);now rewrite !word_pool.
 - change(mm RadixRAMTrie.Pair[sub_term f(rename left(RadixPoolSteps.mstore l));sub_term f(rename left(RadixPoolSteps.mstore r))]=mm RadixRAMTrie.Pair[mem l;mem r]);now rewrite L,R. Qed.
Lemma delivery {U:Set} rawdb n pool origin slots b q r u v e d (tail o:term label U):
 W.path RadixPoolHost.pos RadixPoolHost.table(RadixPoolQuery.request pool origin slots b q r(var tt))d d(RadixPoolQuery.response pool origin slots u v e(var tt))->
 W.path pos table(ready rawdb n b q r(package pool origin slots(cmd Save[tail;o])))(1+d)(1+d)(finish rawdb n pool origin slots u v e tail o).
Proof. intro P;set(caller:=cmd Keep[mem rawdb;word n;cmd Save[tail;o]]);pose proof(@W.transferred _ _ _ _ left(fun _:unit=>caller)RadixPoolHost.pos pos RadixPoolHost.table table (fun _=>eq_refl)pool_table _ _ _ _ P)as Run.
 change(W.path pos table(equation(sub_term(fun _:unit=>caller)(rename left(RadixPoolSteps.mstore pool)))(mm RadixRAMTrie.Read[sub_term(fun _:unit=>caller)(rename left(RadixPoolQuery.key b));l RadixPoolHost.ReadBody[sub_term(fun _:unit=>caller)(rename left(RadixPoolQuery.key q));sub_term(fun _:unit=>caller)(rename left(RadixPoolQuery.key r));sub_term(fun _:unit=>caller)(rename left(RadixPoolSteps.mstore origin));sub_term(fun _:unit=>caller)(rename left(RadixPoolSteps.mstore slots));caller]]))d d
 (equation(l(RadixPoolHost.Evidence(RadixPositionTable.closed0 e))[sub_term(fun _:unit=>caller)(rename left(RadixPoolSteps.mstore pool));sub_term(fun _:unit=>caller)(rename left(RadixPoolSteps.mstore origin));sub_term(fun _:unit=>caller)(rename left(RadixPoolSteps.mstore slots));sub_term(fun _:unit=>caller)(rename left(RadixPoolQuery.key u));sub_term(fun _:unit=>caller)(rename left(RadixPoolQuery.key u));sub_term(fun _:unit=>caller)(rename left(RadixPoolQuery.key v));sub_term(fun _:unit=>caller)(rename left(RadixPoolQuery.key v));sub_term(fun _:unit=>caller)(rename left(RadixPoolQuery.key(RadixPositionTable.start e)));sub_term(fun _:unit=>caller)(rename left(RadixPoolQuery.key(RadixPositionTable.name e)));sub_term(fun _:unit=>caller)(rename left(RadixPoolQuery.key(RadixPositionTable.finish e)))])caller))in Run;
 rewrite !mem_pool,!word_pool in Run;step1;exact Run. Qed.
Lemma count_size lib:CompactScope.entries lib<=RadixArgumentLayout.lib_size lib.
Proof. induction lib;cbn [CompactScope.entries];unfold RadixArgumentLayout.lib_size in *;cbn[library_node nodes];lia. Qed.
Lemma derived {U:Set} w rs t n id p ic b r a A B(held:term label U):let xs:=map RadixBackendIndexed.decoded rs in let q:=RadixPoolHeadFacts.stmt xs(number n)(number id)in let site:=child xs(number p)0 in let dom:=child xs q 0 in
 RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length rs<2^w->length n=w->length id=w->length p=w->number id<number n->placed xs q(raw_node(ClosedTarget.node prod_tag A B))->placed xs(number p)(proof_node(use_code(number id)ic))->RadixPoolHeadFacts.source xs(number n)site ic b r a->
 exists d,W.path pos table(origin t n id p held)d d(ready t n(digits w b)(digits w dom)(digits w r)held) /\ d<=107*w+177.
Proof. intros xs q site dom M U0 Bound N J Pp Less PI Pl Src;destruct(@head U w rs t n id p ic A B held M U0 Bound N J Pp Less PI Pl)as[tag[f[e[d[Tag[Lf[Le[Begin C]]]]]]]];fold xs site q dom in Begin.
 assert(X:placed xs site(proof_node ic))by(eapply(@located_child _ _ _ 0 _ Pl);reflexivity).
 assert(Si:S site<2^w)by(eapply at_bound;[exact X|unfold xs;now rewrite length_map]);assert(Num:number(digits w site)=site)by(apply digits_number;lia).
 destruct Src as[A' B' l a|j a A' B' InnerId PT].
 - change(RadixBackendScope.scope_tag(tag,f)=eApp)in Tag;rewrite(@kind_app tag f Tag)in Begin.
   destruct(@inline U w rs t n(digits w site)(digits w dom)f e held M U0(digits_length _ _)ltac:(now rewrite Num)Lf Le)as[di[Go Ci]];rewrite Num in Go;exists(d+di);split;[eapply W.link;[exact Begin|exact Go]|lia].
 - change(RadixBackendScope.scope_tag(tag,f)=eUse j)in Tag;destruct(@kind_use tag f j Tag)as[K Eq];rewrite K in Begin.
   destruct(@shared U w rs t n(digits w site)(digits w dom)f e A' B' held M U0 Bound(digits_length _ _)ltac:(now rewrite Num)N Lf Le ltac:(now rewrite Eq)ltac:(now rewrite Eq))as[di[Go Ci]];
   rewrite Num,Eq in Go;exists(d+di);split;[eapply W.link;[exact Begin|exact Go]|lia]. Qed.
Theorem typed_application {U:Set} w raw rs0 lib m rs ids k org body arg id ty(tail o:term label U):let f:=S(S w)in let xs:=map RadixBackendIndexed.decoded rs0 in let n:=CompactScope.entries lib in let ts:=RadixJointBounds.forest lib in
 RadixRAMBuild.registered w rs0 raw->Forall(RadixBackendIndexed.uniform w)rs0->length rs0<2^w->placed xs 0(library_node lib)->
 scoped_file lib=true->2*RadixArgumentLayout.lib_size lib<=2^w->RadixInternKeys.valid f m rs->Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->nth_error(requests lib)k=Some(wants_type(descriptor org(Some(beta body arg)))(statement_field id)ty)->
 let pool:=RadixPoolDirectory.store_for w lib in let origins:=RadixPositionTable.origin_db w lib in let positions:=RadixPositionTable.position_db f rs ts in
 exists p j i h start d code,placed xs p(proof_node(use_code j code)) /\nth_error(RadixAddressed.request_links(RadixAddressed.assign_file lib 0))k=Some(Some(i,h)) /\
 let e:=RadixPositionTable.at_pos f rs(AdaptiveMarker.embed arg,start)in
 W.path pos table(facts_head raw(digits w n)(digits w j)(digits w p)pool origins positions tail o)d d(finish raw(digits w n)pool origins positions(digits f i)(digits f h)e tail o) /\(RadixPositionTable.closed0 e=true<->ClosedTarget.closed 0 arg) /\d<=116*w+19*f+220.
Proof. intros f xs n ts Raw Uniform Bound File Scoped Cap Valid All Req pool origins positions.
 destruct(@RadixPoolTyped.at_request lib k org body arg id ty Req)as[b[r[a[q[i[h[At[Slot[B[D[Occ Eq]]]]]]]]]]];
 pose proof(@RadixPoolHeadFacts.file_rows xs lib 0 n File eq_refl)as Situated;apply nth_error_In in At;apply(proj1(Forall_forall _ _)Situated)in At;destruct At as[p[j[code[A[B0[Pl[Use[Ty[Dom Src]]]]]]]]].
 assert(N:n<2^w)by(pose proof(count_size lib);pose proof(nonempty_size(library_node lib));unfold n,RadixArgumentLayout.lib_size in *;lia).
 assert(J:number(digits w j)=j)by(apply digits_number;lia);assert(Pp:number(digits w p)=p)by(apply digits_number;pose proof(located_size _ _ _ Pl)as Sz;unfold xs in Sz;rewrite length_map in Sz;lia).
 assert(Nn:number(digits w n)=n)by(apply digits_number,N);set(held:=package pool origins positions(cmd Save[tail;o])).
 destruct(@derived U w rs0 raw(digits w n)(digits w j)(digits w p)code b r a A B0 held Raw Uniform Bound(digits_length _ _)(digits_length _ _)(digits_length _ _)
 ltac:(now rewrite J,Nn)ltac:(now rewrite J,Nn)ltac:(now rewrite J,Pp)ltac:(now rewrite Pp,Nn))as[g[Path C0]];
 rewrite J,Nn in Path;change(W.path pos table(origin raw(digits w n)(digits w j)(digits w p)held)g g(ready raw(digits w n)(digits w b)(digits w(child xs(RadixPoolHeadFacts.stmt xs n j)0))(digits w r)held))in Path;rewrite <-Dom in Path.
 destruct(@RadixPoolQuery.lookup unit w lib m rs ids b q r i h a(var tt)Scoped Cap Valid All B D Occ)as[start[d[Pos[Read[Closed Cost]]]]];rewrite Eq in Read,Closed;set(e:=RadixPositionTable.at_pos f rs(AdaptiveMarker.embed arg,start))in *.
 exists p,j,i,h,start,(1+(g+(1+d))),code;split;[exact Pl|];split;[exact Slot|];cbv zeta;split.
 - step1;eapply W.link;[exact Path|apply delivery,Read].
 - split;[exact Closed|fold f in Cost;lia]. Qed.
Print Assumptions typed_application.
