From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixGroupCollect.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Fixpoint volume {X}(t:T.trie X):nat:=match t with T.Fork l r=>1+volume l+volume r|_=>1 end.
Lemma growth {X} a(v:X):forall t,volume(T.write a v t)<=volume t+2*length a.
Proof. induction a as[|b a IH];intros t;[destruct t;cbn;lia|].
 destruct t as[|x|l r],b;cbn [length T.write volume];pose proof(IH (@T.Empty X));cbn[volume]in *;try lia;
 [pose proof(IH r)|pose proof(IH l)];lia. Qed.
Lemma overwrite {X} a(v:X):forall t x,T.read a t=Some x->volume(T.write a v t)=volume t.
Proof. induction a as[|b a IH];intros[|y|l r]x R;try discriminate;try reflexivity;
 destruct b;cbn[T.write T.read volume]in *;erewrite IH by exact R;reflexivity. Qed.
Lemma collected_volume f rows:Forall(fun z:record=>length(fst z)=f)rows->volume(fst(collect rows))<=1+2*f*length rows.
Proof. induction 1 as[|[a x] rs L Width IH];[cbn;lia|].
 change(volume(fst(accumulate(a,x)(collect rs)))<=1+2*f*S(length rs));destruct(collect rs)as[t ks];cbn[fst]in IH,L;
 unfold accumulate;destruct(T.read a t)as[old|];cbn[fst];[pose proof(growth a(x::old)t)|pose proof(growth a [x]t)];nia. Qed.
Definition empty_at f(t:dictionary):=forall a,length a=f->T.read a t=None \/ T.read a t=Some [].
Definition coverage f(t:dictionary)(todo:list bits)(values:bits->list interval):=forall a,length a=f->
 (In a todo->T.read a t=Some(values a)) /\ (~In a todo->T.read a t=None \/ T.read a t=Some []).
Lemma initial f rs:Forall(fun z:record=>length(fst z)=f)rs->coverage f(fst(collect rs))(snd(collect rs))(fun a=>matches a rs).
Proof. intros All a L;rewrite(order All),(@lookup f rs All a L),nodup_In;split.
 - intro InA;destruct(matches a rs)eqn:M;[exfalso;exact(proj1(no_hits a rs)M InA)|reflexivity].
 - intro N;rewrite(proj2(no_hits a rs)N);now left.
Qed.
Lemma after f a ks t vals:length a=f->T.fits f t->~In a ks->coverage f t(a::ks)vals->coverage f(T.write a [] t)ks vals.
Proof. intros L Fit U Good b Len;rewrite T.read_write by (try rewrite L;assumption).
 destruct(eqs a b)as[<-|Ne]eqn:E;unfold eqs in E;rewrite E;split.
 - contradiction.
 - now right.
 - intro H;apply(proj1(Good b Len));now right.
 - intro H;apply(proj2(Good b Len));cbn;intuition.
Qed.
Section Run.
Context {A:Set}.
Definition directory:=list(bits*list interval).
Fixpoint entries (xs:directory):term label A:=match xs with []=>c Stop[]|(a,hs)::tl=>c Entry[word a;hits hs;entries tl]end.
Definition erase_store t(o:term label A):=equation(store t)(c EraseStore[o]).
Definition drain ks t acc(o:term label A):=equation(keys ks)(c Drain[store t;entries acc;o]).
Definition released gs(o:term label A):=equation(c Collected[entries gs])o.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Lemma discard f t:T.fits f t->empty_at f t->forall o,exists d,W.path pos table(erase_store t o)d d(equation(c Done[])o)/\d<=2*volume t.
Proof. induction 1 as[n|v|n l r FL IL FR IR];intros Gone o.
 - exists 1;split;[fire|cbn;lia].
 - destruct(Gone [] eq_refl)as[E|E];[discriminate|injection E as ->];exists(1+1);split;[step1;fire|cbn;lia].
 - assert(L:empty_at n l)by(intros a N;exact(Gone(false::a)(f_equal S N))).
   assert(R:empty_at n r)by(intros a N;exact(Gone(true::a)(f_equal S N))).
   destruct(IL L(c Output[store r;o]))as[d[P C0]],(IR R o)as[e[Q D]].
   exists(1+(d+(1+e)));split;[step1;eapply W.link;[exact P|];step1;exact Q|cbn[volume];lia].
Qed.
Definition row (vals:bits->list interval)(a:bits):=(a,vals a).
Theorem drain_all f ks:Forall(fun a:bits=>length a=f)ks->NoDup ks->forall t vals acc o,
 T.fits f t->coverage f t ks vals->exists d,W.path pos table(drain ks t acc o)d d(released(rev(map(row vals)ks)++acc)o) /\
 d<=(5*f+9)*length ks+2*volume t+2.
Proof. induction 1 as[|a ks L Width IH];intros No t vals acc o Fit Cover.
 - assert(Gone:empty_at f t)by(intros a L;exact(proj2(Cover a L)ltac:(cbn;tauto))).
   destruct(discard Fit Gone(c NextBranch[entries acc;o]))as[d[P B]];exists(1+(d+1));split;[step1;eapply W.link;[exact P|fire]|cbn[length];lia].
 - apply NoDup_cons_iff in No as[N Distinct].
   assert(H:T.read a t=Some(vals a))by(apply(proj1(Cover a L));now left).
   assert(Fit':T.fits f(T.write a [] t))by(rewrite <-L in *;now apply T.shape_write).
   destruct(IH Distinct (T.write a [] t)vals((a,vals a)::acc)o Fit'(@after f a ks t vals L Fit N Cover))as[d[P B]].
   set(cont:=c Release[word a;keys ks;entries acc;o]).
   pose proof(@opening A a t cont ltac:(now rewrite L))as Open;rewrite H in Open.
   eexists;split.
   + cbn [map rev];rewrite <-app_assoc;cbn[List.app];step1;eapply W.link;[apply duplicate|];step1;eapply W.link;[exact Open|].
     step1;eapply W.link;[apply (@restoring A a t [])|];step1;exact P.
   + rewrite (@overwrite _ a [] t _ H)in B;cbn[length];nia.
Qed.
Definition canonical rs:=map(fun a=>(a,matches a rs))(rev(nodup eqs(map(@fst bits interval)rs))).
Definition start rs(o:term label A):=state(rev rs)(T.Empty,[])(c Output[c Stop[];o]).
Lemma unique_count (xs:list bits):length(nodup eqs xs)<=length xs.
Proof. induction xs as[|a xs IH];[reflexivity|];cbn[nodup length];destruct(in_dec eqs a xs);cbn[length];lia. Qed.
Lemma group_fee f n k vol d e : k<=n->vol<=1+2*f*n->d<=(6*f+11)*n+1->
 e<=(5*f+9)*k+2*vol+2 -> d+(1+e)<=(15*f+20)*n+6.
Proof. intros Len V D E;pose proof(Nat.mul_le_mono_l _ _ (5*f+9)Len);nia. Qed.
Theorem all_groups f rs o:Forall(fun z:record=>length(fst z)=f)rs->exists d,W.path pos table(start rs o)d d(released(canonical rs)o) /\
 d<=(15*f+20)*length rs+6.
Proof. intro Width;pose proof(order Width)as Ord;pose proof(bounds Width)as Fit;pose proof(initial Width)as Cover.
 assert(Fields:Forall(fun a:bits=>length a=f)(snd(collect rs))).
 { rewrite Ord;apply Forall_forall;intros a I;rewrite nodup_In in I;apply in_map_iff in I as[z[<- I]];exact(proj1(Forall_forall _ _)Width z I). }
 assert(N:NoDup(snd(collect rs)))by(rewrite Ord;apply NoDup_nodup).
 destruct(@batch A f rs(c Output[c Stop[];o])Width)as[d[P B]].
 destruct(@drain_all f _ Fields N _ _ [] o Fit Cover)as[e[Q D]];rewrite app_nil_r,<-map_rev in Q;unfold canonical;rewrite <-Ord.
 exists(d+(1+e));split;[eapply W.link;[exact P|];step1;exact Q|].
 eapply group_fee;[|apply(collected_volume Width)|exact B|exact D].
 rewrite Ord;pose proof(unique_count(map(@fst bits interval)rs))as Len;now rewrite length_map in Len.
Qed.
End Run.
Print Assumptions all_groups.
