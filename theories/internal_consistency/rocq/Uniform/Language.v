(** Named templates expand into the actual scoped functional R syntax. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
Import ListNotations FirstOrder FunctionalSyntax.

Inductive expr := V (i:nat) | N (k:nat) | Next (t:expr)
  | Plus (t u:expr) | Times (t u:expr).
Inductive stmt := Eq (t u:expr) | Le (t u:expr) | Bot
  | Both (A B:stmt) | Either (A B:stmt) | Arr (A B:stmt)
  | All (i:nat) (A:stmt) | Ex (i:nat) (A:stmt).
Definition Not A := Arr A Bot.
Definition within i b A := All i (Arr (Le (V i) b) A).
Definition witness i b A := Ex i (Both (Le (V i) b) A).
Definition set {X} (e:nat->X) i x j := if Nat.eqb j i then x else e j.
Definition up {n} (e:nat->term n) i :=
  set (fun k=>trename fsucc (e k)) i (variable fzero).
Fixpoint tm {n} (e:nat->term n) t := match t with
| V i=>e i | N k=>numeral k | Next t=>successor (tm e t)
| Plus t u=>addition (tm e t)(tm e u) | Times t u=>multiplication (tm e t)(tm e u) end.
Fixpoint fm {n} (e:nat->term n) s := match s with
| Eq t u=>equal (tm e t)(tm e u) | Le t u=>less_equal (tm e t)(tm e u) | Bot=>falsity
| Both a b=>conjunction(fm e a)(fm e b) | Either a b=>disjunction(fm e a)(fm e b)
| Arr a b=>implication(fm e a)(fm e b) | All i a=>universal(fm (up e i) a)
| Ex i a=>existential(fm (up e i) a) end.
Lemma tm_sub {n k} (f:Fin n->term k) e v t
 (E:forall i,tsubst f(e i)=v i):tsubst f(tm e t)=tm v t.
Proof. induction t;cbn;auto using subst_numeral;congruence. Qed.
Lemma lift_tm {m n} (f:Fin m->term n) t:
 tsubst(lift_sub f)(trename fsucc t)=trename fsucc(tsubst f t).
Proof. induction t;cbn;congruence. Qed.
Lemma fm_sub {n k} (f:Fin n->term k) e v s
 (E:forall i,tsubst f(e i)=v i):fsubst f(fm e s)=fm v s.
Proof. revert n k f e v E;induction s;intros;cbn;f_equal;auto using tm_sub.
 all:eapply IHs;intro j;unfold up,set;destruct (Nat.eqb j i);cbn;auto;now rewrite lift_tm,E.
Qed.
Lemma instance {n} (e:nat->term n) i s t:
 instantiate(fm(up e i)s)t=fm(set e i t)s.
Proof. unfold instantiate;apply fm_sub;intro j;unfold up,set;destruct(Nat.eqb j i);auto using instance_shift_term. Qed.
Lemma fm_ext {n} (e v:nat->term n) s (E:forall i,e i=v i):fm e s=fm v s.
Proof.
 assert(T:forall t,tm e t=tm v t) by(induction t;cbn;congruence).
 revert n e v E T;induction s;intros;cbn;f_equal;auto.
 all:apply IHs;[intro j|induction t;cbn;try congruence];unfold up,set;destruct(Nat.eqb _ i);congruence.
Qed.
Lemma ex_write {n} G (e:nat->term n) i s t:derives G(fm(set e i t)s)->derives G(fm e(Ex i s)).
Proof. intro H;apply(existential_intro _ _ _ t);now rewrite instance. Qed.
Lemma all_read {n} G (e:nat->term n) i s t:derives G(fm e(All i s))->derives G(fm(set e i t)s).
Proof. intro H;rewrite <-instance;exact(universal_elim _ _ _ t H). Qed.
Definition names {n} (v:nat->nat) : nat->term n :=fun i=>numeral(v i).
Lemma at_name {n} v i j s: @fm n(set(names v)i(numeral j))s=fm(names(set v i j))s.
Proof. apply fm_ext;intro k;unfold names,set;destruct (k=?i);reflexivity. Qed.
Definition empty {n}:nat->term n:=fun _=>zero.
