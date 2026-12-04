(** Split a single natural number, retaining ordinary equality of points. *)
From Stdlib Require Import Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
Import FirstOrder FunctionalSyntax.

Definition point := option nat.
Definition canonical : nat -> point := @Some nat.
Definition ghost : point := None.
Definition pi (N:nat) (x:point) := match x with Some k=>k | None=>N end.
Definition next N x := canonical (S (pi N x)).
Definition plus N x y := canonical (pi N x + pi N y).
Definition times N x y := canonical (pi N x * pi N y).
Definition leq N x y := pi N x <= pi N y.

Fixpoint eval N {n} (rho:Fin n->point) (t:term n) : point := match t with
| variable i=>rho i | zero=>canonical 0 | successor u=>next N (eval N rho u)
| addition u v=>plus N (eval N rho u) (eval N rho v)
| multiplication u v=>times N (eval N rho u) (eval N rho v) end.
Fixpoint sat N {n} (rho:Fin n->point) (A:formula n) : Prop := match A with
| equal t u=>eval N rho t=eval N rho u | less_equal t u=>leq N(eval N rho t)(eval N rho u)
| falsity=>False | implication p q=>sat N rho p->sat N rho q
| conjunction p q=>sat N rho p /\ sat N rho q | disjunction p q=>sat N rho p \/ sat N rho q
| universal p=>forall x,sat N (fin_match x rho)p | existential p=>exists x,sat N(fin_match x rho)p end.
Fixpoint value N (v:nat->point) t : point := match t with
| V i=>v i | N k=>canonical k | Next t=>next N (value N v t)
| Plus t u=>plus N(value N v t)(value N v u) | Times t u=>times N(value N v t)(value N v u) end.
Fixpoint holds N (v:nat->point) s : Prop := match s with
| Eq t u=>value N v t=value N v u | Le t u=>leq N(value N v t)(value N v u)
| Bot=>False | Both a b=>holds N v a /\ holds N v b | Either a b=>holds N v a \/ holds N v b
| Arr a b=>holds N v a->holds N v b | All i a=>forall x,holds N(set v i x)a
| Ex i a=>exists x,holds N(set v i x)a end.
Definition origin : Fin 0 -> point := fun i=>match i with end.

Lemma eval_ren N {n m} (f:Fin n->Fin m) v e (t:term n) (agreement:forall i,v(f i)=e i):
 eval N v(trename f t)=eval N e t.
Proof. induction t;cbn;congruence. Qed.
Lemma lift N {n} rho (t:term n) x : eval N(fin_match x rho)(trename fsucc t)=eval N rho t.
Proof. apply eval_ren;reflexivity. Qed.
Lemma num N {n} rho k : @eval N n rho(numeral k)=canonical k.
Proof. induction k;cbn;[reflexivity|now rewrite IHk]. Qed.
Lemma template N {n} rho (env:nat->term n) v t (agree:forall i,eval N rho(env i)=v i):
 eval N rho(tm env t)=value N v t.
Proof. induction t;cbn;try apply num;congruence. Qed.
Lemma expansion N s {n} rho (env:nat->term n) v (agree:forall i,eval N rho(env i)=v i):
 sat N rho(fm env s)<->holds N v s.
Proof.
 revert n rho env v agree;induction s;intros;cbn [fm sat holds].
 - now rewrite !(template N rho env v _ agree).
 - now rewrite !(template N rho env v _ agree).
 - reflexivity.
 - now rewrite (IHs1 _ rho env v agree),(IHs2 _ rho env v agree).
 - now rewrite (IHs1 _ rho env v agree),(IHs2 _ rho env v agree).
 - now rewrite (IHs1 _ rho env v agree),(IHs2 _ rho env v agree).
 - assert (up_eq:forall x j,eval N(fin_match x rho)(up env i j)=set v i x j).
   { intros;unfold up,set;destruct(j=?i);cbn;auto;now rewrite lift. }
   split;intros h x;apply (IHs _ _ _ _ (up_eq x)),h.
 - assert (up_eq:forall x j,eval N(fin_match x rho)(up env i j)=set v i x j).
   { intros;unfold up,set;destruct(j=?i);cbn;auto;now rewrite lift. }
   split;intros [x h];exists x;apply (IHs _ _ _ _ (up_eq x)),h.
Qed.
Print Assumptions expansion.
