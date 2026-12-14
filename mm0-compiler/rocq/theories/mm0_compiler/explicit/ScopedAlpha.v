From Stdlib Require Import List PeanoNat Bool.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.MM0Compiler.Explicit Require Scoped.
Import ListNotations.

(** Resolve an atom to its nearest binder or its original free name.
    A formal is a family applied to its declared dependency atoms. *)
Inductive name := bound (level:nat) | free (key:nat).
Definition under v:=match v with bound i=>bound (S i)|free a=>free a end.
Fixpoint locate ctx a:=match ctx with []=>free a | b::ks=>
 if a=?b then bound 0 else under (locate ks a) end.
Definition same a b:=match a,b with bound i,bound j|free i,free j=>i=?j|_,_=>false end.
Lemma same_name a b : same a b=true <-> a=b.
Proof. destruct a,b;cbn;try rewrite Nat.eqb_eq;split;congruence. Qed.
Fixpoint compare ds l r e f:=match e,f with
 | Scoped.atom a,Scoped.atom b=>same (locate l a) (locate r b)
 | Scoped.formal i,Scoped.formal j=>(i=?j) && forallb (fun a=>same (locate l a) (locate r a)) (ds i)
 | Scoped.symbol i,Scoped.symbol j=>i=?j
 | Scoped.ap a b,Scoped.ap x y=>compare ds l r a x && compare ds l r b y
 | Scoped.bind t a e,Scoped.bind u b f=>(t=?u) && compare ds (a::l) (b::r) e f
 | _,_=>false end.
Definition equivalent ds:=compare ds [] [].
Definition agree {n} l r (p q:Scoped.env n):=forall a b,locate l a=locate r b -> p a=q b.
Lemma under_inj a b : under a=under b -> a=b.
Proof. destruct a,b;cbn;intro H;inversion H;reflexivity. Qed.
Lemma enter_agree {n} l r (p q:Scoped.env n) a b : agree l r p q ->
 agree (a::l) (b::r) (Scoped.enter a p) (Scoped.enter b q).
Proof. intros H i j E;cbn [locate] in E;unfold Scoped.enter,Scoped.put.
 destruct (Nat.eqb_spec i a), (Nat.eqb_spec j b);subst;
 destruct (Nat.eq_dec _ _), (Nat.eq_dec _ _);try congruence;
 try (destruct (locate l i) in E;discriminate);try (destruct (locate r j) in E;discriminate).
 f_equal;apply H,under_inj,E. Qed.
Lemma compare_read ds e : forall f l r,compare ds l r e f=true ->
 forall m (car ops:nat->Term nat m) F n (s:Scoped.sub m n) (p q:Scoped.env n),
 agree l r p q -> Scoped.read m car ops ds F e s p=Scoped.read m car ops ds F f s q.
Proof. induction e;intros f l r C m car ops F n s p q A;destruct f;cbn [compare] in C;try discriminate;cbn [Scoped.read].
 - apply A;now apply same_name.
 - apply andb_true_iff in C as [I C];apply Nat.eqb_eq in I;subst.
   f_equal;apply map_ext_in;intros a K;apply A,same_name,(proj1 (forallb_forall _ _) C),K.
 - apply Nat.eqb_eq in C;now subst.
 - apply andb_true_iff in C as [L R];f_equal;[eapply IHe1|eapply IHe2];eauto.
 - apply andb_true_iff in C as [I C];apply Nat.eqb_eq in I;subst.
   f_equal;eapply IHe;[exact C|apply enter_agree,A]. Qed.
Theorem read_alpha ds e f : equivalent ds e f=true ->
 forall m car ops F n (s:Scoped.sub m n) (r:Scoped.env n),
 Scoped.read m car ops ds F e s r=Scoped.read m car ops ds F f s r.
Proof. intros E m car ops F n s r;eapply compare_read;[exact E|];intros a b H;inversion H;reflexivity. Qed.
Lemma reflex ds ctx e : compare ds ctx ctx e e=true.
Proof. revert ctx;induction e;intro ctx;cbn [compare];try now rewrite Nat.eqb_refl,?IHe,?IHe1,?IHe2.
 - apply same_name;reflexivity.
 - rewrite Nat.eqb_refl;apply forallb_forall;intros;apply same_name;reflexivity.
 - now rewrite IHe1,IHe2. Qed.
Print Assumptions read_alpha.
