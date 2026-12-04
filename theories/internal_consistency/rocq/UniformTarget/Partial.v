(** Visser's relational Q-minus, G1--G9, on the actual virtual class.
    Addition and multiplication are graphs restricted to three admitted arguments. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Selector Standard.
From UniformTarget Require Import Cut.
Import ListNotations FirstOrder FunctionalSyntax.

Definition graph {n} (op : term n -> term n -> term n) (x y z : term n) :=
  conjunction (good x) (conjunction (good y) (conjunction (good z) (equal (op x y) z))).
Local Definition left_of {n G} {a b : formula n} (d : derives G (conjunction a b)) := conjunction_left n G a b d.
Local Definition right_of {n G} {a b : formula n} (d : derives G (conjunction a b)) := conjunction_right n G a b d.
Local Definition value_of {n G op x y z} (d : @derives n G (graph op x y z)) := right_of (right_of (right_of d)).
Local Definition ad1 {n G op x y z} (d : @derives n G (graph op x y z)) := left_of d.
Local Definition ad2 {n G op x y z} (d : @derives n G (graph op x y z)) := left_of (right_of d).
Local Definition ad3 {n G op x y z} (d : @derives n G (graph op x y z)) := left_of (right_of (right_of d)).
Lemma put {n} G op (x y z : term n) : derives G (good x) -> derives G (good y) -> derives G (good z) ->
  derives G (equal (op x y) z) -> derives G (graph op x y z).
Proof. intros. apply conjunction_intro; [assumption|]. apply conjunction_intro; [assumption|]. now apply conjunction_intro. Qed.
Lemma chain {n} G (x y z : term n) (a : derives G (equal x y)) (b : derives G (equal y z)) : derives G (equal x z).
Proof.
  pose (P := equal (trename fsucc x) (variable fzero)).
  assert (inst : forall t, instantiate P t = equal x t) by
    (intro; unfold instantiate,P; cbn [fsubst tsubst fin_match]; now rewrite instance_shift_term).
  rewrite <- inst. eapply equality_replace; [exact b|now rewrite inst].
Qed.
Lemma succ_eq {n} G (x y : term n) (eq : derives G (equal x y)) : derives G (equal (successor x) (successor y)).
Proof.
  pose (P := equal (successor (trename fsucc x)) (successor (variable fzero))).
  assert (inst : forall t, instantiate P t = equal (successor x) (successor t)) by
    (intro; unfold instantiate,P; cbn [fsubst tsubst fin_match]; now rewrite instance_shift_term).
  rewrite <-inst. eapply equality_replace; [exact eq|rewrite inst;apply equality_refl].
Qed.
Lemma add_eq {n} G (s t u : term n) (eq : derives G (equal s t)) : derives G (equal (addition s u) (addition t u)).
Proof.
  pose (P := equal (trename fsucc (addition s u)) (addition (variable fzero) (trename fsucc u))).
  assert (inst : forall t, instantiate P t = equal (addition s u) (addition t u)) by
    (intro; unfold instantiate,P; cbn [fsubst]; rewrite instance_shift_term; cbn [tsubst fin_match]; now rewrite instance_shift_term).
  rewrite <-inst. eapply equality_replace; [exact eq|rewrite inst;apply equality_refl].
Qed.
Theorem injective {n} G (x y : term n) (gx : derives G (good x)) (gy : derives G (good y)) :
  derives G (implication (equal (successor x) (successor y)) (equal x y)).
Proof. exact (left_of (right_of (pair_laws G x y gx gy))). Qed.
Theorem nonzero {n} G (x : term n) (gx : derives G (good x)) : derives G (neg (equal (successor x) zero)).
Proof. exact (left_of (pair_laws G x x gx gx)). Qed.
Theorem pred {n} G (x : term n) (gx : derives G (good x)) : derives G (disjunction (equal x zero) (predecessor x)).
Proof. exact (implication_elim _ _ _ _ (predecessor_rule G x) gx). Qed.
Theorem single {n} G op (x y z w : term n) (p : derives G (graph op x y z)) (q : derives G (graph op x y w)) :
  derives G (equal z w).
Proof. eapply chain; [apply eq_sym_rule;exact (value_of p)|exact (value_of q)]. Qed.
Theorem add_zero {n} G (x : term n) (gx : derives G (good x)) : derives G (graph addition x zero x).
Proof. apply put; [exact gx|apply (all_standard _ _ 0)|exact gx|exact (left_of (right_of (right_of (pair_laws G x x gx gx))))]. Qed.
Theorem add_next {n} G (x y z : term n) (closed : derives G closure) (p : derives G (graph addition x y z)) :
  derives G (graph addition x (successor y) (successor z)).
Proof.
  apply put; [exact (ad1 p)|exact (advance _ _ closed (ad2 p))|exact (advance _ _ closed (ad3 p))|].
  eapply chain; [exact (left_of (right_of (right_of (right_of (pair_laws G x y (ad1 p) (ad2 p))))))|
    apply succ_eq; exact (value_of p)].
Qed.
Theorem mul_zero {n} G (x : term n) (gx : derives G (good x)) : derives G (graph multiplication x zero zero).
Proof. apply put; [exact gx|apply (all_standard _ _ 0)|apply (all_standard _ _ 0)|
  exact (left_of (right_of (right_of (right_of (right_of (pair_laws G x x gx gx))))))]. Qed.
Theorem mul_next {n} G (x y z w : term n) (closed : derives G closure)
  (m : derives G (graph multiplication x y z)) (a : derives G (graph addition z x w)) :
  derives G (graph multiplication x (successor y) w).
Proof.
  apply put; [exact (ad1 m)|exact (advance _ _ closed (ad2 m))|exact (ad3 a)|].
  eapply chain; [exact (right_of (right_of (right_of (right_of (right_of (pair_laws G x y (ad1 m) (ad2 m)))))))|].
  eapply chain; [apply add_eq; exact (value_of m)|exact (value_of a)].
Qed.
Print Assumptions add_next.
Print Assumptions mul_next.
