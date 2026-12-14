(** Nonnegative univariate polynomials in the largest free input. *)
From Equations Require Import Equations.
From Stdlib Require Import Arith.PeanoNat Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From PTSrk Require Import -(notations) Syntax.
From Pi1Limits Require Import GroundProofAtoms GroundProofSubstitution GroundProofCostTerms.
Import FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Inductive poly := constant (c:nat) | input | plus (p q:poly) | times (p q:poly).
Fixpoint run p z := match p with
 | constant c=>c | input=>z | plus a b=>run a z+run b z | times a b=>run a z*run b z end.
Fixpoint compose p q := match p with
 | constant c=>constant c | input=>q | plus a b=>plus(compose a q)(compose b q)
 | times a b=>times(compose a q)(compose b q) end.
Lemma substitution p q z : run(compose p q)z=run p(run q z).
Proof. induction p;cbn [compose run];congruence. Qed.
Lemma monotone p x y (le:x<=y):run p x<=run p y.
Proof. induction p;cbn [run];auto using Nat.add_le_mono,Nat.mul_le_mono. Qed.
Fixpoint term_price {n}(t:term n):poly := match t with
 | variable _=>input | zero=>constant 0 | successor s=>plus(constant 1)(term_price s)
 | addition a b=>plus(term_price a)(term_price b) | multiplication a b=>times(term_price a)(term_price b) end.
Definition fits {n} (v:Fin n->nat) z:=forall i,v i<=z.
Lemma term_fits {n} (t:term n) v z (h:fits v z):value v t<=run(term_price t)z.
Proof. induction t;cbn [term_price run value];auto using Nat.add_le_mono,Nat.mul_le_mono;lia. Qed.
Lemma extended {n} (v:Fin n->nat) i z b (h:fits v z)(le:i<=b): fits(add_digit v i)(z+b).
Proof. intro j;dependent elimination j;cbn [add_digit fin_match];[lia|eapply Nat.le_trans;[apply h|lia]]. Qed.
Definition atom_price {n}(x y:term n):=
 plus(constant(37+eval_nodes x+eval_nodes y))(times(constant 7)(plus(term_price x)(term_price y))).
Definition compound_price L R:=plus(constant 6)(plus L R).
Definition binder_price {n}(t:term n) P :=
 let N:=term_price t in
 let C:=compose P (plus input N) in
 plus(constant(eval_nodes t+40))(times(plus(constant 1)N)(plus(constant 12)C)).

Fixpoint degree p := match p with
 | constant _=>0 | input=>1 | plus a b=>Nat.max(degree a)(degree b)
 | times a b=>degree a+degree b end.
Lemma monomial p z : run p z <= run p 1 * S z ^ degree p.
Proof.
 induction p as [c| |a ia b ib|a ia b ib];cbn [run degree].
 - rewrite Nat.pow_0_r,Nat.mul_1_r;reflexivity.
 - rewrite Nat.pow_1_r;lia.
 - rewrite Nat.mul_add_distr_r. apply Nat.add_le_mono.
   + eapply Nat.le_trans;[exact ia|]. apply Nat.mul_le_mono_l,Nat.pow_le_mono_r;[lia|apply Nat.le_max_l].
   + eapply Nat.le_trans;[exact ib|]. apply Nat.mul_le_mono_l,Nat.pow_le_mono_r;[lia|apply Nat.le_max_r].
 - rewrite Nat.pow_add_r. eapply Nat.le_trans;[apply Nat.mul_le_mono;[exact ia|exact ib]|];nia.
Qed.
