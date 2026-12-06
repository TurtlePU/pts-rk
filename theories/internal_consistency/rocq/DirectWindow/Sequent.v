(** Universally closing each sequent lets a finite observation of a rule
    compare its premises and conclusion at a single quantifier level. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From DirectWindow Require Import Window.
Import E ListNotations.
Fixpoint arity_term t := match t with Var i=>S i|Zero=>0|Succ t|Exp t=>arity_term t
 | Add x y|Mul x y=>Nat.max(arity_term x)(arity_term y) end.
Fixpoint arity a := match a with Eq s t|Le s t=>Nat.max(arity_term s)(arity_term t)
 | Bot=>0|Imp a b|And a b|Or a b=>Nat.max(arity a)(arity b)
 | All b|Ex b=>Nat.pred(arity b) end.
Lemma term_agree t v w : (forall i,i<arity_term t -> v i=w i) -> term_value v t=term_value w t.
Proof. induction t;cbn;intro h;auto;try solve [rewrite IHt;auto|rewrite IHt1,IHt2;auto;intros;apply h;lia].
Qed.
Lemma agree a : forall v w, (forall i,i<arity a->v i=w i) -> (holds v a <-> holds w a).
Proof.
 induction a;intros v w h;cbn [arity] in h;cbn [holds].
 all: try solve [rewrite(term_agree t v w ltac:(intros;apply h;lia)),
  (term_agree t0 v w ltac:(intros;apply h;lia));reflexivity].
 all: try solve [rewrite(IHa1 v w ltac:(intros;apply h;lia)),(IHa2 v w ltac:(intros;apply h;lia));tauto|tauto].
 all: assert(ext:forall x,holds(extend x v)a <-> holds(extend x w)a) by
   (intro x;apply IHa;intros [|i] hi;cbn;auto;apply h;lia).
 - split;intros all x;apply ext,all.
 - split;intros [x ok];exists x;apply ext,ok.
Qed.
Fixpoint bind n a := match n with 0=>a|S n=>All(bind n a) end.
Lemma bind_values n a : forall v, holds v (bind n a) <->
 forall w,(forall i,w(n+i)=v i)->holds w a.
Proof.
 induction n as [|n ih];intros v;simpl.
 - split;[intros val w agreement;apply (proj1(holds_ext a v w ltac:(intro i;symmetry;apply agreement))),val|intro all;apply all;auto].
 - setoid_rewrite ih. split.
   + intros all w equal;apply (all(w n)w);intros [|i];simpl;[now rewrite Nat.add_0_r|].
     rewrite Nat.add_succ_r;apply equal.
   + intros all x w equal;apply all;intro i;replace(S(n+i))with(n+S i)by lia;apply(equal(S i)).
Qed.
Definition sequent := (list formula * formula)%type.
Definition body q := fold_right Imp (snd q)(fst q).
Definition sentence (q:sequent) := bind (arity(body q))(body q).
Definition valid (q:sequent) := forall v,(forall b,In b(fst q)->holds v b)->holds v(snd q).
Lemma context_value G a v : holds v(fold_right Imp a G) <->
 ((forall b,In b G->holds v b)->holds v a).
Proof.
 induction G as [|b G ih];simpl.
 - split;[auto|intro h;apply h;intros x f;contradiction].
 -
 rewrite ih;split.
   + intros f ctx;apply f;intuition.
   + intros f h env;apply f;intros z [<-|i];auto.
Qed.
Theorem closed q v : holds v(sentence q) <-> valid q.
Proof.
 unfold sentence;rewrite bind_values;split.
 - intros all w;set(m:=arity(body q));set(u:=fun i=>if i <? m then w i else v(i-m)).
   assert(back:forall i,u(m+i)=v i).
   { intro i;unfold u;destruct(Nat.ltb_spec(m+i)m);[lia|f_equal;lia]. }
   pose proof(all u back)as hu.
   apply context_value. apply(proj1(agree(body q)u w ltac:(intros i h;unfold u;destruct(Nat.ltb_spec i m);[reflexivity|unfold m in *;lia])) hu).
 - intros val w _;apply context_value,val.
Qed.
Print Assumptions closed.
