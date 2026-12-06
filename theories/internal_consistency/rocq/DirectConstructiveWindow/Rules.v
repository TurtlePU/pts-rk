(** Relative validity of the original rule inventory, including arithmetic
    induction and the classical object-language rule. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From DirectWindow Require Import Window Replay Sequent Rule Ports Observer.
From DirectConstructiveWindow Require Import Reading.
Import E ListNotations.
Section Rules.
Variable R:Prop.
Lemma axioms a (rule:A.axiom a) : forall v,truth R v a.
Proof.
 destruct rule;intro v;cbn [truth Not Iff term_value].
 all:try solve[unfold bit,J;repeat match goal with
 | |- context[?l =? ?r] => destruct(Nat.eqb_spec l r)
 | |- context[?l <=? ?r] => destruct(Nat.leb_spec l r)
 end;cbn [Nat.pow];try lia;tauto].
 - apply bits;left;apply Nat.eqb_eq;rewrite Nat.pow_succ_r by lia;lia.
 - intros [base steps] x;induction x as [|x ih];[apply replaced in base;exact base|].
 exact(proj1(equiv R A (extend x v)(extend(S x)v) A.next_subst ltac:(intros [|i];reflexivity)) (steps x ih)).
Qed.
Definition row q := forall v,(forall p,In p(fst q)->truth R v p)->truth R v(snd q).
Lemma context G a v : truth R v(fold_right Imp a G) <->
 ((forall p,In p G->truth R v p)->truth R v a).
Proof. induction G as [|b G ih];cbn.
 - split;[auto|intro h;apply h;intros x f;contradiction].
 - rewrite ih;split.
   + intros f ctx;apply f;[apply ctx;now left|intros p mem;apply ctx;now right].
   + intros f h env;apply f;intros z [<-|i];auto.
Qed.
Lemma bind_values n a : forall v,truth R v(bind n a) <->
 forall w,(forall i,w(n+i)=v i)->truth R w a.
Proof.
 induction n as [|n ih];intro v;cbn [bind truth].
 - split;[intros val w agreement;apply(Reading.agreement _ _ v w ltac:(intros;symmetry;apply agreement)),val|intro all;apply all;auto].
 - setoid_rewrite ih;split.
   + intros all w equal;apply(all(w n)w);intros [|i];cbn;[now rewrite Nat.add_0_r|rewrite Nat.add_succ_r;apply(equal i)].
   + intros all x w equal;apply all;intro i;replace(S n+i)with(n+S i)by lia;apply(equal(S i)).
Qed.
Lemma closed q v : truth R v(sentence q) <-> row q.
Proof.
 unfold sentence;rewrite bind_values;split.
 - intros all w;set(m:=arity(body q));set(u:=fun i=>if i <? m then w i else v(i-m)).
   assert(back:forall i,u(m+i)=v i) by (intro i;unfold u;destruct(Nat.ltb_spec(m+i)m);[lia|f_equal;lia]).
   apply context. apply(proj1(agreement R(body q)u w ltac:(intros i h;unfold u;destruct(Nat.ltb_spec i m);[reflexivity|unfold m in *;lia]))).
   exact(all u back).
 - intros val w _;apply context,val.
Qed.
Lemma shifted a x v : truth R(extend x v)(shift_formula a) <-> truth R v a.
Proof. exact(renamed R a S (extend x v)). Qed.
Lemma local p q (rule:instance p q) : Forall row p -> row q.
Proof.
 destruct rule;intro parts;repeat match goal with h:Forall _ (_::_) |- _ => inversion h;clear h;subst end;
 unfold row in *;cbn [fst snd] in *;intros v ctx;cbn [truth Not] in *.
 - auto.
 - apply axioms;assumption.
 - eauto.
 - apply renamed,H1;intros b used;apply renamed,ctx,in_map,used.
 - intro ha;apply H1;intros d [<-|used];auto.
 - eauto.
 - split;eauto.
 - apply H1 in ctx;tauto.
 - apply H1 in ctx;tauto.
 - intro use;apply use;left;auto.
 - intro use;apply use;right;auto.
 - apply stable;intro fail;apply(H1 v ctx);intros [left|right];apply fail.
   + match goal with h:forall u,(forall p,In p(a::G)->_) -> _ |- _ => apply h end.
     intros d [<-|inside];auto.
   + match goal with h:forall u,(forall p,In p(b::G)->_) -> _ |- _ => apply h end.
     intros d [<-|inside];auto.
 - apply explode;exact(H1 v ctx).
 - apply decide_relative.
 - intro x;apply H1;intros b h;apply in_map_iff in h as [c [<- m]];apply shifted,ctx,m.
 - apply replaced,H1,ctx.
 - intro use;apply use;exists(term_value v t);apply replaced,H1,ctx.
 - apply stable;intro fail;apply(H1 v ctx);intros [x ha];apply fail,(proj1(shifted b x v)).
   match goal with h:forall v, _ -> truth _ _ (shift_formula b) |- _ => apply h end.
   intros c [<-|inside];auto;apply in_map_iff in inside as [d [<- hd]];apply shifted,ctx,hd.
 - apply bits;left;apply Nat.eqb_refl.
 - specialize(H1 v ctx);apply bits in H1 as [same|ans];[|apply explode,ans].
   apply Nat.eqb_eq in same;apply replaced;rewrite <-same;apply replaced;auto.
Qed.
Theorem lawful names ws (fields:writable names ws):truth R zero_env(ledger names ws).
Proof.
 induction ws as [|w rest ih];cbn [ledger map fold_right truth unit];[exact I|split].
 - destruct(fields w(or_introl eq_refl))as [law]. unfold spec,clause;apply context;intro all;apply closed.
   apply(local _ _ law),Forall_forall;intros q mem;apply(closed q zero_env),all,in_map,mem.
 - apply ih;intros x h;apply fields;auto using in_cons.
Qed.
End Rules.
Print Assumptions axioms.
Print Assumptions lawful.
