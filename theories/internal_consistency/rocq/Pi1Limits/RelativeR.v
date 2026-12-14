(** Classical object R read relative to an arbitrary answer proposition.
    Its double-negation rule is discharged by stability of the translation. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require FirstOrderModel.
Import FirstOrder FunctionalSyntax ListNotations.
Module R:=FirstOrderModel.
Unset Implicit Arguments.

Definition J (B P:Prop):=(P->B)->B.
Lemma congr B P Q (eq:P<->Q):J B P <-> J B Q.
Proof. unfold J;tauto. Qed.
Lemma unit B P:P->J B P.
Proof. unfold J;tauto. Qed.

Section Model.
Variable B:Prop.
Variable M:R.structure.
Local Abbreviation at_term:=(R.term_at M).
Local Abbreviation extend:=(@R.extend M).
Fixpoint read {n}(v:Fin n->R.carrier M)(a:formula n):Prop:=match a with
 |equal x y=>J B(R.same M(at_term v x)(at_term v y))
 |less_equal x y=>J B(R.leq M(at_term v x)(at_term v y))|falsity=>B
 |implication p q=>read v p -> read v q|conjunction p q=>read v p /\ read v q
 |disjunction p q=>J B(read v p \/ read v q)
 |universal p=>forall x,read(R.extend M v x)p
 |existential p=>J B(exists x,read(R.extend M v x)p) end.
Lemma stable {n}(a:formula n):forall v,J B(read v a)->read v a.
Proof.
 induction a;intro v;cbn [read];unfold J in *;try tauto.
 - specialize(IHa2 v);tauto.
 - specialize(IHa1 v);specialize(IHa2 v);tauto.
 - intros h x;apply IHa;intros reject;apply h;intro all;apply reject,all.
Qed.
Lemma explode {n}(v:Fin n->R.carrier M)p:B->read v p.
Proof. intros fail;apply stable;unfold J;auto. Qed.

Variable ok:R.congruence M.
Lemma ext {n} p (u v:Fin n->R.carrier M) (eq:forall i,R.same M(u i)(v i)):
 read u p <-> read v p.
Proof.
 revert u v eq;induction p;intros u v eq;cbn [read].
 - apply congr,R.same_ext;auto using R.term_ext.
 - apply congr,R.order_ok;auto using R.term_ext.
 - reflexivity.
 - now rewrite (IHp1 _ _ eq),(IHp2 _ _ eq).
 - now rewrite (IHp1 _ _ eq),(IHp2 _ _ eq).
 - apply congr;now rewrite (IHp1 _ _ eq),(IHp2 _ _ eq).
 - apply R.all_ext;intro x;apply IHp;intro i;dependent elimination i;[apply R.refl,ok|apply eq].
 - apply congr,R.ex_ext;intro x;apply IHp;intro i;dependent elimination i;[apply R.refl,ok|apply eq].
Qed.
Lemma ren {m} p:forall n(f:Fin m->Fin n)v,
 read v(frename f p)<->read(fun i=>v(f i))p.
Proof.
 induction p;intros n' f v;cbn [read frename];try (rewrite !R.term_ren;reflexivity);
 try solve [reflexivity|now rewrite IHp1,IHp2|apply congr;now rewrite IHp1,IHp2].
 all: first [apply R.all_ext|apply congr,R.ex_ext];intro x;rewrite IHp;
 apply ext;intro i;dependent elimination i;apply R.refl,ok.
Qed.
Lemma sub {m} p:forall n(s:Fin m->term n)v,
 read v(fsubst s p)<->read(fun i=>at_term v(s i))p.
Proof.
 induction p;intros n' s v;cbn [read fsubst];try (rewrite !R.term_sub;reflexivity);
 try solve [reflexivity|now rewrite IHp1,IHp2|apply congr;now rewrite IHp1,IHp2].
 all: first [apply R.all_ext|apply congr,R.ex_ext];intro x;rewrite IHp;
 apply ext;intro i;dependent elimination i;cbn [lift_sub fin_match];
 [apply R.refl,ok|rewrite R.term_ren;apply R.refl,ok].
Qed.
Lemma instance {n} p t (v:Fin n->R.carrier M):
 read v(instantiate p t)<->read(R.extend M v(at_term v t))p.
Proof. unfold instantiate;rewrite sub;apply ext;intro i;dependent elimination i;apply R.refl,ok. Qed.
Definition respects {n}(v:Fin n->R.carrier M)(G:list(formula n)):=forall a,In a G->read v a.
Lemma added {n} (v:Fin n->R.carrier M) G A (env:respects v G)(one:read v A):respects v(A::G).
Proof. intros a [<-|inside];auto. Qed.
Lemma lifted {n}(v:Fin n->R.carrier M)G x (env:respects v G):respects(R.extend M v x)(map(frename fsucc)G).
Proof. intros a has;apply in_map_iff in has as [c [<- has]];apply(proj2(ren _ _ _ _));apply env,has. Qed.
Variable axioms:forall n A,@axiom n A->forall v,read v A.

Theorem sound {n} G (A:formula n)(pr:derives G A):forall v,respects v G -> read v A.
Proof.
 induction pr;intros v env;cbn [read neg] in *.
 - apply env,H.
 - exact(axioms _ _ H v).
 - intros h;apply IHpr,added;assumption.
 - exact(IHpr1 v env(IHpr2 v env)).
 - split;auto.
 - exact(proj1(IHpr v env)).
 - exact(proj2(IHpr v env)).
 - apply unit;left;auto.
 - apply unit;right;auto.
 - apply stable;intro reject;apply (IHpr1 v env);intros [a|b];apply reject;
   [apply IHpr2|apply IHpr3];apply added;assumption.
 - intro x;apply IHpr,lifted,env.
 - apply(proj2(instance _ _ _)),IHpr,env.
 - apply unit;exists(at_term v t);apply(proj1(instance _ _ _)),IHpr,env.
 - apply stable;intro reject;apply(IHpr1 v env);intros [x a];apply reject.
   apply(proj1(ren B0 (S n) fsucc (R.extend M v x)));apply IHpr2,added;auto using lifted.
 - exact(stable A v (IHpr v env)).
 - apply unit,R.refl,ok.
 - apply stable;intro reject;apply(IHpr1 v env);intro eq.
   pose proof(proj1(instance _ _ _)(IHpr2 v env))as at_t.
   assert(eqv:forall i,R.same M(R.extend M v(at_term v t)i)(R.extend M v(at_term v u)i)).
   { intro i;dependent elimination i;[exact eq|apply R.refl,ok]. }
   exact(reject(proj2(instance _ _ _)(proj1(ext A _ _ eqv)at_t))).
Qed.
End Model.
Print Assumptions sound.
