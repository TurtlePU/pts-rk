(** On the initial segment below a standard numeral, object R proves the
    predecessor decomposition used by the von Neumann successor formula. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
Import ListNotations FirstOrder FunctionalSyntax.

Definition member {n} (x y : term n) := conjunction (less_equal x y) (neg (equal x y)).

Lemma replace_left {n} G (x : term n) i j (named : derives G (equal x (numeral i))) :
  derives G (less_equal (numeral i) (numeral j)) -> derives G (less_equal x (numeral j)).
Proof.
  intro h; pose (P := less_equal (variable (@fzero n)) (numeral j)).
  assert (inst : forall t, instantiate P t = less_equal t (numeral j))
    by (intro t; unfold P, instantiate; cbn [fsubst tsubst fin_match]; now rewrite subst_numeral).
  rewrite <- inst. eapply equality_replace; [apply eq_sym_rule; exact named|now rewrite inst].
Qed.

Lemma apart {n} G (x : term n) i j (named : derives G (equal x (numeral i))) (diff : i <> j) :
  derives G (neg (equal x (numeral j))).
Proof.
  pose (P := neg (equal (variable (@fzero n)) (numeral j))).
  assert (inst : forall t, instantiate P t = neg (equal t (numeral j)))
    by (intro t; unfold P, instantiate, neg; cbn [fsubst tsubst fin_match]; now rewrite subst_numeral).
  rewrite <- inst. eapply equality_replace; [apply eq_sym_rule; exact named|].
  rewrite inst. apply theory, ax_neq, diff.
Qed.

Lemma named_member {n} G (x : term n) i j :
  derives G (equal x (numeral i)) -> i < j -> derives G (member x (numeral j)).
Proof.
  intros named ltij; apply conjunction_intro.
  - eapply replace_left; [exact named|apply numeral_order; lia].
  - eapply apart; [exact named|lia].
Qed.

Lemma before_successor {n} G (x : term n) i :
  derives G (member x (numeral (S i))) ->
  derives G (disjunction (equal x (numeral i)) (member x (numeral i))).
Proof.
  intro inside; eapply bound_cases; [exact (conjunction_left _ _ _ _ inside)|].
  intros j hj. destruct (Nat.eq_dec j (S i)) as [->|hj'].
  - apply source_ex_falso. eapply implication_elim; [apply under; exact (conjunction_right _ _ _ _ inside)|apply here_rule].
  - destruct (Nat.eq_dec j i) as [->|diff]; [apply disjunction_left, here_rule|].
    apply disjunction_right. eapply named_member; [apply here_rule|lia].
Qed.

Lemma into_successor {n} G (x : term n) i :
  derives G (disjunction (equal x (numeral i)) (member x (numeral i))) ->
  derives G (member x (numeral (S i))).
Proof.
  intro sides; eapply disjunction_elim; [exact sides|eapply named_member; [apply here_rule|lia]|].
  eapply bound_cases; [exact (conjunction_left _ _ _ _ (here_rule G (member x (numeral i))))|].
  intros j hj. eapply named_member; [apply here_rule|lia].
Qed.

(** The two codings start at zero and one. The second domain omits zero. *)
Definition start (shifted : bool) := if shifted then 1 else 0.
Definition domain {n} (shifted : bool) (x : term n) :=
  if shifted then neg (equal x zero) else equal x x.

Lemma domain_name {n} G shifted i :
  @derives n G (domain shifted (numeral (i + start shifted))).
Proof.
  destruct shifted; [apply theory; change (@axiom n (neg (equal (numeral (i+1)) (numeral 0)))); apply ax_neq; lia|apply equality_refl].
Qed.

Lemma first_empty {n} G shifted (x : term n) :
  derives G (domain shifted x) -> derives G (neg (member x (numeral (start shifted)))).
Proof.
  intro dom; apply implication_intro.
  pose proof (here_rule G (member x (numeral (start shifted)))) as inside.
  eapply bound_cases; [exact (conjunction_left _ _ _ _ inside)|].
  intros j hj; destruct shifted; cbn [start] in *.
  - destruct j as [|[|j]]; try lia.
    + eapply implication_elim; [apply under, under; exact dom|apply here_rule].
    + eapply implication_elim; [apply under; exact (conjunction_right _ _ _ _ inside)|apply here_rule].
  - assert (j=0) by lia; subst j.
    eapply implication_elim; [apply under; exact (conjunction_right _ _ _ _ inside)|apply here_rule].
Qed.
Print Assumptions before_successor.
Print Assumptions into_successor.
Print Assumptions first_empty.
