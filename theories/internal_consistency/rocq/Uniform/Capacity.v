(** Admission facts for any proposed capacity, including nonstandard terms. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates Selector.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lhs d := (conjunction_left _ _ _ _ d).
Local Abbreviation rhs d := (conjunction_right _ _ _ _ d).
Local Abbreviation mp d h := (implication_elim _ _ _ _ d h).
Local Abbreviation names m z := (set(valuation m)1 z).
Lemma height_fit {n} G (m z:term n)(h:derives G(level m z)):derives G(less_equal m z).
Proof. exact(lhs(lhs h)). Qed.
Lemma nonempty {n} G (m z:term n)(h:derives G(level m z)):derives G(less_equal(numeral 1)z).
Proof. exact(lhs(rhs(lhs h))). Qed.
Lemma top_admitted {n} G (m z:term n)(h:derives G(level m z)):derives G(less_equal z z).
Proof. exact(lhs(rhs(rhs(lhs h)))). Qed.
Lemma compare_keys {n} G (m z x y:term n)(h:derives G(level m z))
 (a:derives G(less_equal x z))(b:derives G(less_equal y z)):
 derives G(disjunction(less_equal x y)(less_equal y x)).
Proof.
 pose(env:=names m z). pose(order:=rhs(rhs(rhs(lhs h)))).
 pose(body:=Either (Le(V 6)(V 7)) (Le(V 7)(V 6))).
 pose(D:=mp(all_read G env 6 (Arr(Le(V 6)(V 1))(within 7(V 1)body))x order)a).
 exact(mp(all_read G(set env 6 x)7(Arr(Le(V 7)(V 1))body)y D)b).
Qed.
Theorem reject_zero {n} G (m:term n) : derives G(neg(level m zero)).
Proof.
 apply implication_intro.
 exact(mp(above_bound _ 1 0 ltac:(lia))(nonempty _ m zero (here_rule _ _))).
Qed.
Print Assumptions compare_keys.
Print Assumptions reject_zero.
