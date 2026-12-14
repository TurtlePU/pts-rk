From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryJobHost RadixOrdinaryPiSteps.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryDecisionRun.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition input {U:Set} a b p synth t z(o:term label U):=equation(prev RadixOrdinaryDecide.PiTask[node(agent Pair)[word a;word b];node(agent Leaf)[word p];store synth;store t;store z;o])(prev RadixOrdinaryDecide.CheckPi[]).
Definition pointed {U:Set} s x e p a b synth t z(o:term label U):=equation(val_(Some(s,x,e)))(c Head[store synth;word(plusbit p true);word a;word b;store t;store z;o]).
Lemma head {U:Set} f synth t z a b p s x e(o:term label U):RadixRAMTrie.fits f synth->length p=f->length x=f->length e=f->RadixRAMTrie.read p synth=Some(s,x,e)->
 exists d,RadixBackendWire.path pos table(input a b p synth t z o)d d(pointed s x e p a b synth t z o) /\ d<=9*f+14.
Proof. intros F P X E S;destruct(@get U p synth(c Root[word(plusbit p true);word a;word b;store t;store z;o])ltac:(now rewrite P))as[n[Read Cost]];rewrite S in Read,Cost;cbn[RadixRAMTrie.entry_fee]in Cost;
 eexists;split;[do 3(eapply RadixBackendWire.link;[fire|]);eapply RadixBackendWire.link;[apply copy|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact Read|fire]|lia]. Qed.
Definition empty_out {U:Set} xs b synth t z(o:term label U):=quit(map word xs)b(store synth)(store t)(store z)o.
Lemma close {U:Set} xs yes synth t z(o:term label U):RadixBackendWire.path pos table(empty_out xs yes synth t z o)(expense xs+1)(expense xs+1)(out yes(store synth)(store t)(store z)o).
Proof. unfold empty_out,quit,final;eapply RadixBackendWire.link;[apply clears|fire]. Qed.
Lemma fail_head {U:Set} s x e p a b synth t z(o:term label U):pi s=false->RadixBackendWire.path pos table(pointed s x e p a b synth t z o)1 1(empty_out[x;e;plusbit p true;a;b]false synth t z o).
Proof. intro No;apply RadixBackendWire.one,RadixBackendWire.firing;cbn -[pi] ; now rewrite No. Qed.
Lemma pass_head {U:Set} s x e p a b synth t z(o:term label U):pi s=true->RadixBackendWire.path pos table(pointed s x e p a b synth t z o)1 1(clear[ word x;word e](store z)(node(native_mem(RadixRAMTrie.New RadixRAMTrie.Read))[word(plusbit p true);c Left[word a;word b;store synth;store t;o]])).
Proof. intro Yes;apply RadixBackendWire.one,RadixBackendWire.firing;cbn -[pi];now rewrite Yes. Qed.
Definition eqid a b:=RadixOrdinaryDecide.wheneq(number a?=number b).
Lemma eqid_spec a b:length a=length b->(eqid a b=true<->a=b). Proof. apply RadixOrdinaryDecisionRun.numeq. Qed.
Definition compare_pair {U:Set} a b u v synth t z(o:term label U):=cmp(word u)(word a)(c First[word v;word b;store synth;store t;store z;o]).
Lemma compare_ids {U:Set} f a b u v synth t z(o:term label U):length a=f->length b=f->length u=f->length v=f->exists d,
 RadixBackendWire.path pos table(compare_pair a b u v synth t z o)d d(out(eqid u a&&eqid v b)(store synth)(store t)(store z)o) /\d<=12*f+16.
Proof. intros A B Ulen V;set(first:=eqid u a);set(last:=c(Last first)[store synth;store t;store z;o]);
 pose proof(@minus_ U u a(c First[word v;word b;store synth;store t;store z;o])ltac:(lia))as S;
 pose proof(@minus_ U v b last ltac:(lia))as T;
 pose proof(@clears U[diff u a;u;a](word v)(node(ap(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[word b;last]))as E;
 pose proof(@close U[diff v b;v;b](first&&eqid v b)synth t z o)as F;
 assert(L:length(diff u a)=f)by(unfold diff;rewrite RadixOrdinaryDecideNative.dwidth by lia;exact Ulen);
 assert(M:length(diff v b)=f)by(unfold diff;rewrite RadixOrdinaryDecideNative.dwidth by lia;exact V);
 eexists;split;[eapply RadixBackendWire.link;[exact S|];eapply RadixBackendWire.link with(h:=clear[ word(diff u a);word u;word a](word v)(node(ap(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[word b;last]));[unfold last,first,eqid,returned;destruct(number u?=number a);fire|];eapply RadixBackendWire.link;[exact E|];eapply RadixBackendWire.link;[exact T|];eapply RadixBackendWire.link with(h:=empty_out[diff v b;v;b](first&&eqid v b)synth t z o);[unfold returned,eqid;destruct(number v?=number b);fire|exact F]|cbn[expense];lia]. Qed.
Theorem nonproduct {U:Set} f synth t z a b p s x e(o:term label U):RadixRAMTrie.fits f synth->length p=f->length x=f->length e=f->length a=f->length b=f->RadixRAMTrie.read p synth=Some(s,x,e)->pi s=false->
 exists d,RadixBackendWire.path pos table(input a b p synth t z o)d d(out false(store synth)(store t)(store z)o)/\d<=14*f+22.
Proof. intros Fit P X E A B Read No;destruct(@head U f synth t z a b p s x e o Fit P X E Read)as[n[Run C]];eexists;split;[eapply RadixBackendWire.link;[exact Run|];eapply RadixBackendWire.link;[apply fail_head,No|apply close]|cbn[expense];rewrite plusbit_length;lia]. Qed.
Theorem product {U:Set} f synth t z a b p s x e left u right v last lk rk(o:term label U):RadixRAMTrie.fits f synth->RadixRAMTrie.fits f z->length p=f->length x=f->length e=f->length a=f->length b=f->length u=f->length right=f->length v=f->length last=f->
 RadixRAMTrie.read p synth=Some(s,x,e)->pi s=true->left=plusbit p true->RadixRAMTrie.read left z=Some(lk,u,right)->RadixRAMTrie.read right z=Some(rk,v,last)->
 exists d,RadixBackendWire.path pos table(input a b p synth t z o)d d(out(eqid u a&&eqid v b)(store synth)(store t)(store z)o)/\
 ((eqid u a&&eqid v b)=true<->u=a /\v=b) /\d<=39*f+54.
Proof. intros Fit Width P X E A B Ul R V End Read IsPi -> LeftVal RightVal;
 destruct(@head U f synth t z a b p s x e o Fit P X E Read)as[n[Head C]];
 set(l:=plusbit p true);assert(L:length l=f)by(unfold l;now rewrite plusbit_length);
 pose proof(@clears U[x;e](store z)(node(native_mem(RadixRAMTrie.New RadixRAMTrie.Read))[word l;c Left[word a;word b;store synth;store t;o]]))as Clear;
 destruct(@get U l z(c Left[word a;word b;store synth;store t;o])ltac:(now rewrite L))as[h[First C1]];fold l in LeftVal;rewrite LeftVal in First,C1;
 destruct(@get U right z(c Right[word u;word a;word b;store synth;store t;o])ltac:(now rewrite R))as[g[Second C2]];rewrite RightVal in Second,C2;
 pose proof(@clears U[last](word u)(node(ap(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[word a;c RadixOrdinaryJobHost.First[word v;word b;store synth;store t;store z;o]]))as Drop;
 destruct(@compare_ids U f a b u v synth t z o A B Ul V)as[j[Compare C3]];
 eexists;split;[eapply RadixBackendWire.link;[exact Head|];eapply RadixBackendWire.link;[apply pass_head,IsPi|];eapply RadixBackendWire.link;[exact Clear|];eapply RadixBackendWire.link;[exact First|];do 2(eapply RadixBackendWire.link;[fire|]);eapply RadixBackendWire.link;[exact Second|];do 2(eapply RadixBackendWire.link;[fire|]);eapply RadixBackendWire.link;[exact Drop|exact Compare]|split;[rewrite andb_true_iff,!eqid_spec by lia;tauto|cbn[RadixRAMTrie.entry_fee]in C1,C2;cbn[expense];lia]]. Qed.
Print Assumptions product.
