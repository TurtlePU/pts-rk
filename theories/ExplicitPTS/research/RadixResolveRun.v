From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixResolvePorts RadixResolveWords.
From PTSrk.ExplicitPTS.research Require RadixVerdictWire RadixChoiceQuery.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation run:=(RadixBackendWire.path pos table).
Inductive check:=Fixed(b:bool)|Apply(i j:nat)(key:list bool)(closed:bool)(mark lhs rhs:pick).
Definition condition f l r marker(x:check):=match x with Fixed _=>True|Apply i j key _ m p q=>
 S i<2^f /\S j<2^f /\denotes f l r i marker m /\denotes f l r i key p /\denotes f l r j key q end.
Fixpoint requests {A:Set} f xs:term label A:=match xs with []=>inp Nil[]|Fixed b::tl=>inp(Guard b)[requests f tl]
 |Apply i j key closed _ _ _::tl=>inp(Applied closed)[num Mem f i;num Mem f j;word Mem key;requests f tl]end.
Definition guardpair b:RadixVerdictWire.pairing:=(RadixVerdictWire.guard 0,RadixVerdictWire.guard(if b:bool then 0 else 1)).
Definition window p:=RadixVerdictWire.window(fst(value p))(snd(value p)).
Fixpoint comparisons xs:=match xs with []=>[]|Fixed b::tl=>guardpair b::comparisons tl
 |Apply _ _ _ closed m p q::tl=>(window p,window q)::guardpair(closed || negb(hit m))::comparisons tl end.
Definition root {A:Set} f x:term label A:=match x with RadixVerdictWire.guard n=>out GuardRoot[num Mem f n]|RadixVerdictWire.window i n=>out WindowRoot[num Mem f i;num Mem f n]end.
Fixpoint roots {A:Set} f xs:term label A:=match xs with []=>out PNil[]|(a,b)::tl=>out PairCell[root f a;root f b;roots f tl]end.
Definition prefix {A:Set} f a b(o:term label A):=c Prefix[root f a;root f b;o].
Definition enter {A:Set} f xs l r marker(o:term label A):=go(requests f xs)(memory l)(memory r)(word Mem marker)(num Mem f 0)o.
Definition done_ {A:Set} f rows l r marker(o:term label A):=equation(c Built[roots f rows;memory l;memory r;word Mem marker;num Mem f 0])o.

Lemma fixed {A:Set} f (b:bool) tl l r marker(o:term label A):
 let u:=RadixVerdictWire.guard 0 in let v:=RadixVerdictWire.guard(if b then 0 else 1)in
 run(enter f(Fixed b::tl)l r marker o)(1+((1+2*f)+1))(1+((1+2*f)+1))(enter f tl l r marker(prefix f u v o)).
Proof. intros;eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[apply guard_made|fire]. Qed.

Definition flow {A:Set} f tl(o:term label A):=c Flow[requests f tl;num Mem f 0;o].
Definition task {A:Set} f j key tl(o:term label A):=c Task[num Mem f j;word Mem key;flow f tl o].
Definition after_marker {A:Set} f i j key pass tl l r marker(o:term label A):=
 equation(task f j key tl o)(c(OpenTask pass)[memory l;memory r;word Mem marker;num Field f i]).

Lemma marker_stage {A:Set} f i j key b m p q tl l r marker(o:term label A):S i<2^f->RadixChoiceIndex.valid f(l,r)->denotes f l r i marker m->
 exists d,run(enter f(Apply i j key b m p q::tl)l r marker o)d d(after_marker f i j key(b || negb(hit m))tl l r marker o) /\ d<=32*f+54.
Proof. intros I V D;destruct D as[D[M E]];set(t:=task f j key tl o);set(pass:=b || negb(hit m)).
 set(front:=c(BodyCopy b)[word Mem marker;memory l;memory r;t]).
 set(second:=c(MarkerCopy b)[num Field f i;num Field f i;memory l;memory r;t]).
 set(third:=c(MarkerResult b)[word Mem marker;num Field f i;t]).
 pose proof(@copy A Field Field(digits f i)front)as F;rewrite digits_length in F.
 pose proof(@copy A Mem Key marker second)as S0;rewrite M in S0.
 destruct(@query A f i marker l r m third I V(conj D(conj M E)))as[d[P C0]].
 set(k:=c(DroppedID pass)[num Mem f(snd(value m));memory l;memory r;word Mem marker;num Field f i;t]).
 set(z:=c(DroppedLength pass)[memory l;memory r;word Mem marker;num Field f i;t]).
 pose proof(@erased A(digits f(fst(value m)))k)as X;pose proof(@erased A(digits f(snd(value m)))z)as Y;rewrite digits_length in X,Y.
 eexists;split;[step1;eapply RadixBackendWire.link;[exact F|];step1;eapply RadixBackendWire.link;[exact S0|];step1;eapply RadixBackendWire.link;[exact P|];
 step1;eapply RadixBackendWire.link;[exact X|];step1;eapply RadixBackendWire.link;[exact Y|fire]|lia]. Qed.

Lemma two_roots {A:Set} f i j key pass p q tl l r marker(o:term label A):
 S i<2^f->S j<2^f->RadixChoiceIndex.valid f(l,r)->denotes f l r i key p->denotes f l r j key q->
 exists d,run(after_marker f i j key pass tl l r marker o)d d
 (enter f(Fixed pass::tl)l r marker(prefix f(window p)(window q)o)) /\ d<=56*f+90.
Proof. intros I J V L R;destruct L as[D[W X]];set(g:=flow f tl o).
 set(k:=c(Classes pass)[num Field f i;num Mem f j;memory l;memory r;word Mem marker;g]).
 set(left:=c(LeftRoot pass)[num Mem f j;word Key key;word Mem marker;g]).
 set(target:=c(TargetField pass)[word Key key;memory l;memory r;root f(window p);word Mem marker;g]).
 set(right:=c(RightRoot pass)[root f(window p);word Mem marker;g]).
 pose proof(@copy A Key Key key k)as A0;rewrite W in A0.
 destruct(@query A f i key l r p left I V(conj D(conj W X)))as[d[P C0]].
 pose proof(@cast A(digits f j)target)as T;rewrite digits_length in T.
 destruct(@query A f j key l r q right J V R)as[e[Q C1]].
 eexists;split;[step1;eapply RadixBackendWire.link;[exact A0|];step1;eapply RadixBackendWire.link;[exact P|];step1;eapply RadixBackendWire.link;[exact T|];step1;eapply RadixBackendWire.link;[exact Q|];step1;fire|lia]. Qed.

Theorem resolve {A:Set} f l r marker xs:RadixChoiceIndex.valid f(l,r)->Forall(condition f l r marker)xs->
 forall(o:term label A),exists d,run(enter f xs l r marker o)d d(done_ f(comparisons xs)l r marker o) /\d<=(91*f+154)*length xs+1.
Proof. intros V All;induction All as[|x xs X All IH];intros o.
 - exists 1;split;[fire|cbn;lia].
 - destruct x as[b|i j key b m p q].
   + set(u:=RadixVerdictWire.guard 0);set(vv:=RadixVerdictWire.guard(if b then 0 else 1)).
     destruct(IH(prefix f u vv o))as[d[P C0]];eexists;split;[eapply RadixBackendWire.link;[apply fixed|];eapply RadixBackendWire.link;[exact P|fire]|cbn[length];nia].
   + destruct X as[I[J[M[L R]]]];set(pass:=b || negb(hit m));set(tail:=prefix f(window p)(window q)o).
     destruct(@marker_stage A f i j key b m p q xs l r marker o I V M)as[d[P C0]].
     destruct(@two_roots A f i j key pass p q xs l r marker o I J V L R)as[e[Q C1]].
     set(u:=RadixVerdictWire.guard 0);set(vv:=RadixVerdictWire.guard(if pass then 0 else 1)).
     destruct(IH(prefix f u vv tail))as[v[Go C2]].
     eexists;split;[eapply RadixBackendWire.link;[exact P|];eapply RadixBackendWire.link;[exact Q|];eapply RadixBackendWire.link;[apply fixed|];eapply RadixBackendWire.link;[exact Go|];step1;fire|cbn[length];nia]. Qed.
Print Assumptions resolve.
