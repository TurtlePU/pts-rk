(** Tarski semantics for the exact functional R rules with setoid equality.
    The five R schemes are imposed independently of the logical rules. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
Import ListNotations FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Record structure := {
 carrier:Type; z:carrier; next:carrier->carrier; plus:carrier->carrier->carrier;
 times:carrier->carrier->carrier; same:carrier->carrier->Prop; leq:carrier->carrier->Prop
}.
Record congruence (M:structure):Prop := {
 refl:forall x,same M x x; sym:forall x y,same M x y -> same M y x;
 trans:forall x y z,same M x y -> same M y z -> same M x z;
 successor_ok:forall x y,same M x y -> same M(next M x)(next M y);
 addition_ok:forall a b c d,same M a b -> same M c d -> same M(plus M a c)(plus M b d);
 times_ok:forall a b c d,same M a b -> same M c d -> same M(times M a c)(times M b d);
 order_ok:forall a b c d,same M a b -> same M c d -> (leq M a c <-> leq M b d)
}.

Lemma all_ext {X:Type}(P Q:X->Prop)(same_at:forall x,P x<->Q x):
 (forall x,P x)<->forall x,Q x.
Proof. split;intros all x;apply same_at,all. Qed.
Lemma ex_ext {X:Type}(P Q:X->Prop)(same_at:forall x,P x<->Q x):
 (exists x,P x)<->exists x,Q x.
Proof. split;intros [x one];exists x;apply same_at,one. Qed.

Section Semantics.
Variable M:structure.
Local Abbreviation X:=(carrier M).
Definition extend {n} (v:Fin n->X) x:=fin_match x v.
Fixpoint term_at {n} (v:Fin n->X) (t:term n):X:=
 match t with variable i=>v i|zero=>z M|successor a=>next M(term_at v a)
 |addition a b=>plus M(term_at v a)(term_at v b)
 |multiplication a b=>times M(term_at v a)(term_at v b) end.
Fixpoint formula_at {n} (v:Fin n->X)(p:formula n):Prop:=
 match p with equal a b=>same M(term_at v a)(term_at v b)
 |less_equal a b=>leq M(term_at v a)(term_at v b)|falsity=>False
 |implication a b=>formula_at v a -> formula_at v b
 |conjunction a b=>formula_at v a /\ formula_at v b
 |disjunction a b=>formula_at v a \/ formula_at v b
 |universal a=>forall x,formula_at(extend v x)a
 |existential a=>exists x,formula_at(extend v x)a end.
Variable ok:congruence M.

Lemma term_ext {n}(u v:Fin n->X)t (eq:forall i,same M (u i)(v i)):
 same M(term_at u t)(term_at v t).
Proof. induction t;cbn;auto using refl,successor_ok,addition_ok,times_ok. Qed.
Lemma same_ext a b c d (ab:same M a b)(cd:same M c d):same M a c <-> same M b d.
Proof. split;intro h;eauto using trans,sym. Qed.
Lemma formula_ext {n} p (u v:Fin n->X) (eq:forall i,same M(u i)(v i)):
 formula_at u p <-> formula_at v p.
Proof.
 revert u v eq;induction p;intros u v eq;cbn.
 - apply same_ext;apply term_ext,eq.
 - apply order_ok;auto using term_ext.
 - reflexivity.
 - now rewrite (IHp1 _ _ eq),(IHp2 _ _ eq).
 - now rewrite (IHp1 _ _ eq),(IHp2 _ _ eq).
 - now rewrite (IHp1 _ _ eq),(IHp2 _ _ eq).
 - apply all_ext;intro x;apply IHp;intro i;dependent elimination i;[apply refl,ok|apply eq].
 - apply ex_ext;intro x;apply IHp;intro i;dependent elimination i;[apply refl,ok|apply eq].
Qed.
Lemma term_ren {m n} (f:Fin m->Fin n) v t:
 term_at v(trename f t)=term_at (fun i=>v(f i)) t.
Proof. induction t;cbn;congruence. Qed.
Lemma term_sub {m n}(s:Fin m->term n)v t:
 term_at v(tsubst s t)=term_at(fun i=>term_at v(s i))t.
Proof. induction t;cbn;congruence. Qed.
Lemma formula_ren {m} p:forall n(f:Fin m->Fin n)v,
 formula_at v(frename f p)<->formula_at(fun i=>v(f i))p.
Proof.
 induction p;intros n' f v;cbn;try (rewrite !term_ren;reflexivity);
 try solve [reflexivity|now rewrite IHp1,IHp2].
 all: first [apply all_ext|apply ex_ext];intro x;rewrite IHp;
 apply formula_ext;intro i;dependent elimination i;apply refl,ok.
Qed.
Lemma formula_sub {m} p:forall n(s:Fin m->term n)v,
 formula_at v(fsubst s p)<->formula_at(fun i=>term_at v(s i))p.
Proof.
 induction p;intros n' s v;cbn;try (rewrite !term_sub;reflexivity);
 try solve [reflexivity|now rewrite IHp1,IHp2].
 all: first [apply all_ext|apply ex_ext];intro x;rewrite IHp;
 apply formula_ext;intro i;dependent elimination i;cbn [lift_sub fin_match];
 [apply refl,ok|rewrite term_ren;apply refl,ok].
Qed.
Lemma instance {n} p t (v:Fin n->X):
 formula_at v(instantiate p t)<->formula_at(extend v(term_at v t))p.
Proof. unfold instantiate;rewrite formula_sub;apply formula_ext;intro i;dependent elimination i;apply refl,ok. Qed.
Definition respects {n}(v:Fin n->X)(G:list(formula n)):=forall B,In B G->formula_at v B.
Lemma added {n} (v:Fin n->X) G A (env:respects v G)(one:formula_at v A):respects v(A::G).
Proof. intros B [<-|inside];auto. Qed.
Lemma lifted {n}(v:Fin n->X)G x (env:respects v G):respects(extend v x)(map(frename fsucc)G).
Proof. intros B has;apply in_map_iff in has as [C [<- has]];apply(proj2(formula_ren _ _ _ _));apply env,has. Qed.
Variable axioms:forall n A,@axiom n A->forall v,formula_at v A.

Theorem sound (dne:forall P:Prop,~~P->P) {n} G (A:formula n)(pr:derives G A):
 forall v,respects v G -> formula_at v A.
Proof.
 induction pr;intros v env;cbn [formula_at neg] in *.
 - apply env,H.
 - exact(axioms _ _ H v).
 - intros h;apply IHpr,added;assumption.
 - exact(IHpr1 v env(IHpr2 v env)).
 - split;auto.
 - exact(proj1(IHpr v env)).
 - exact(proj2(IHpr v env)).
 - left;auto.
 - right;auto.
 - destruct(IHpr1 v env);[apply IHpr2|apply IHpr3];apply added;assumption.
 - intro x;apply IHpr,lifted,env.
 - apply(proj2(instance _ _ _)),IHpr,env.
 - exists(term_at v t);apply(proj1(instance _ _ _)),IHpr,env.
 - destruct(IHpr1 v env)as [x has].
   apply(proj1(formula_ren B (S n) fsucc (extend v x)));apply IHpr2,added;auto using lifted.
 - exact(dne _ (IHpr v env)).
 - apply refl,ok.
 - apply(proj2(instance _ _ _));pose proof(proj1(instance _ _ _)(IHpr2 v env))as at_t.
   assert(eqv:forall i,same M(extend v(term_at v t)i)(extend v(term_at v u)i)).
   { intro i;dependent elimination i;[apply IHpr1,env|apply refl,ok]. }
   exact(proj1(formula_ext A _ _ eqv)at_t).
Qed.
End Semantics.
Print Assumptions sound.
