From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PRAMNames NetAdd NetALU NetVector PairSchedule.
From PTSrk.ExplicitPTS.research Require Import RadixInternPorts.
From PTSrk.ExplicitPTS.research Require RadixRAMTrie RadixPlainKeys.
Import ListNotations.
Set Implicit Arguments.

Inductive syntax:=Atom(op:list bool)|Binary(op:list bool)(left right:syntax).
Record row:=Row { code:list bool; name:list bool; source:syntax }.
Definition has (rs:list row) t id:=exists r,In r rs /\ source r=t /\ name r=id.
Definition bijective rs:=forall t u i j,has rs t i->has rs u j->(t=u <-> i=j).
Definition leaf_key op:=false::(op++op++op).
Definition pair_key op l r:=true::(op++l++r).
Inductive describes f rs:syntax->list bool->Prop:=
| atom op:length op=f->describes f rs(Atom op)(leaf_key op)
| binary op x y i j:length op=f->length i=f->length j=f->
  has rs x i->has rs y j->describes f rs(Binary op x y)(pair_key op i j).
Definition width f:=1+3*f.
Lemma sized f rs t k:describes f rs t k->length k=width f.
Proof. destruct 1;unfold leaf_key,pair_key,width;cbn [length];rewrite !length_app;lia. Qed.
Lemma has_cons rows r t id:has(r::rows)t id <-> (source r=t /\ name r=id) \/ has rows t id.
Proof. unfold has;split;[intros [z [[<-|I] A]];[now left|right;exists z;auto]|intros [H|[z [I A]]];[exists r|exists z];cbn;auto]. Qed.
Lemma monotone f rows t k r:describes f rows t k->describes f(r::rows)t k.
Proof. destruct 1;constructor;try assumption;apply has_cons;now right. Qed.
Lemma parts (a b c x y z:list bool):length a=length x->length b=length y->
 a++b++c=x++y++z->a=x /\ b=y /\ c=z.
Proof. intros L M E;apply PairSchedule.split_equal in E as[A B];[|assumption].
 apply PairSchedule.split_equal in B as[B C];auto. Qed.
Lemma exact_key f rs t k u h:bijective rs->describes f rs t k->describes f rs u h->
 (t=u <-> k=h).
Proof.
 intros OK P Q;destruct P as [a A|a x y i j A I J XI YJ],Q as [b B|b z v m n B M N ZM VN];
 try solve[split;discriminate].
 - split;[intro E;now injection E as ->|intro E;injection E as E;destruct(parts a a a b b b ltac:(lia) ltac:(lia) E)as[H _];now rewrite H].
 - destruct(OK _ _ _ _ XI ZM)as[L L'],(OK _ _ _ _ YJ VN)as[R R'].
   split;intro E.
   + injection E as -> X Y;apply L in X;apply R in Y;now rewrite X,Y.
   + injection E as E;destruct(parts a i j b m n ltac:(lia) ltac:(lia) E)as[-> [K V]];
     apply L' in K;apply R' in V;now rewrite K,V.
Qed.
Record valid f m rs:=Valid {
 shaped:RadixRAMTrie.fits(width f)m;
 recorded:forall k,length k=width f->forall v,RadixRAMTrie.read k m=Some v <->
                   exists r,In r rs /\ code r=k /\ entry(name r)=v;
 rows_described:Forall(fun r=>describes f rs(source r)(code r))rs;
 rows_sized:Forall(fun r=>length(name r)=f)rs;
 unique:bijective rs
}.
Lemma empty f:valid f RadixRAMTrie.Empty [].
Proof. constructor.
 - apply RadixRAMTrie.empty.
 - intros k L v;rewrite RadixRAMTrie.empty_read;split;[discriminate|intros [r [[] _]]].
 - constructor.
 - constructor.
 - intros t u i j [r [[] _]].
Qed.
Definition extends (old new:list row):=forall r,In r old->In r new.
Definition fresh p rs:=forall r,In r rs->name r<>p.
Definition kept k t p mem rs:=match RadixRAMTrie.read k mem with Some _=>rs|None=>Row k p t::rs end.
Theorem insert f mem rs t k p:valid f mem rs->describes f rs t k->
 length p=f->fresh p rs->
 let mem':=update k p mem in let id:=assigned k p mem in let rs':=kept k t p mem rs in
 valid f mem' rs' /\ has rs' t id /\ extends rs rs' /\
 (forall r,In r rs'->In r rs \/ name r=p).
Proof.
 intros Good Desc L Fresh;destruct Good as[Shape Index Well Sizes Bij].
 pose proof(sized Desc)as Len;unfold update,assigned,kept;destruct(RadixRAMTrie.read k mem)as[v|]eqn:Find.
 - destruct(proj1(Index k Len v)Find)as[z[Z[C V]]].
   assert(D:describes f rs(source z)(code z))by(exact(proj1(Forall_forall _ _)Well _ Z)).
   rewrite C in D;assert(E:t=source z)by(apply(proj2(exact_key Bij Desc D));reflexivity).
   split;[now constructor|];split;[exists z;rewrite <-V;cbn [entry id_of];auto|split;[unfold extends;auto|auto]].
 - assert(No:forall r,In r rs->code r<>k).
   { intros r H C;assert(V:RadixRAMTrie.read k mem=Some(entry(name r)))by(apply Index;[exact Len|exists r;auto]);congruence. }
   assert(Unseen:forall i,~has rs t i).
   { intros i[r[H [T I]]];apply(No r H).
     apply(proj1(exact_key Bij (proj1(Forall_forall _ _)Well _ H) Desc));exact T. }
   split.
   + constructor.
     * rewrite <-Len in Shape|-*;apply RadixRAMTrie.update_shape,Shape.
     * intros h H v;rewrite(@RadixRAMTrie.read_write k(entry p)mem ltac:(now rewrite Len) h ltac:(lia)).
       destruct(list_eq_dec Bool.bool_dec k h)as[<-|N].
       -- split;[intros E;injection E as <-;exists(Row k p t);cbn;auto|intros[r[[<-|M][C V]]];[cbn in V;now rewrite <-V|exfalso;exact(No r M C)]].
       -- rewrite Index by assumption;split;[intros[r[M Pair]];exists r;cbn;auto|].
          intros[r[[<-|M][C V]]];[cbn in C;contradiction|exists r;auto].
     * constructor;[now apply monotone|]. eapply Forall_impl;[|exact Well];intros;now apply monotone.
     * constructor;assumption.
     * intros a b i j H J;apply has_cons in H as[[<- <-]|H];apply has_cons in J as[[<- <-]|J];cbn[source name];
       [tauto| | |now apply Bij].
       -- split;[intro E;subst;exfalso;exact(Unseen _ J)|intro E;subst;destruct J as[r[M [_ V]]];exfalso;exact(Fresh r M V)].
       -- split;[intro E;subst;exfalso;exact(Unseen _ H)|intro E;subst;destruct H as[r[M [_ V]]];exfalso;exact(Fresh r M V)].
   + split;[apply has_cons;left;auto|split;[unfold extends;intros;now right|intros r[<-|M];auto]].
Qed.

Fixpoint encode f(t:ClosedTarget.tree):syntax:=let tok z:=digits f(token_word z)in match t with
 |rank i=>Atom(tok(rank_token i))|symbol i=>Atom(tok(global_token i))|index i=>Atom(tok(index_token i))
 |ClosedTarget.node op l r=>Binary(tok(binary_token op))(encode f l)(encode f r)end.
Fixpoint flatten(t:syntax):list(list bool):=match t with Atom o=>[o]|Binary o l r=>o::flatten l++flatten r end.
Lemma encoded_words f t:flatten(encode f t)=map(fun z=>digits f(token_word z))(prefix t).
Proof. induction t;try reflexivity;cbn;rewrite map_app,IHt1,IHt2;reflexivity. Qed.
Theorem encoding_exact f x y:Forall(fun t=>token_word t<2^f)(prefix x)->Forall(fun t=>token_word t<2^f)(prefix y)->
 (encode f x=encode f y <->x=y).
Proof.
 intros X Y;split;[|now intros ->]. intro E;apply(f_equal flatten)in E;rewrite !encoded_words in E.
 apply(f_equal(map number))in E;rewrite !map_map in E.
 assert(D:forall ts,Forall(fun t=>token_word t<2^f)ts->map(fun x=>number(digits f(token_word x)))ts=map token_word ts).
 { intros ts H;induction H;[reflexivity|cbn [map];now rewrite digits_number,IHForall]. }
 rewrite (D _ X),(D _ Y)in E;apply prefix_inj,RadixPlainKeys.words_injective,E.
Qed.
Print Assumptions insert.
Print Assumptions encoding_exact.
