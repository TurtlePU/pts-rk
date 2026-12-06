(** Code zero at the capacity of an arbitrary actual level. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Selector Capacity Standard.
From UniformTest Require Order.
Import ListNotations FirstOrder FunctionalSyntax.

Lemma zero_at_level {n} G (g b : term n) (lev : derives G (Selector.level g b)) :
  derives G (Order.member zero b).
Proof.
  pose proof (Capacity.nonempty G g b lev) as nonempty.
  assert (apart : derives G (neg (equal b zero))).
  { apply implication_intro. eapply implication_elim; [exact (above_bound _ 1 0 ltac:(lia))|].
    change (@derives n (equal b zero :: G) (instantiate (less_equal (successor zero) (variable fzero)) zero)).
    eapply equality_replace; [apply here_rule|apply under; exact nonempty]. }
  apply conjunction_intro.
  - eapply disjunction_elim; [exact (Standard.compare_at G b 0)| |apply here_rule].
    eapply bound_cases; [apply here_rule|]. intros i hi. assert (i=0) by lia; subst.
    apply source_ex_falso. eapply implication_elim; [apply under,under; exact apart|apply here_rule].
  - apply implication_intro. eapply implication_elim; [apply under;exact apart|apply eq_sym_rule,here_rule].
Qed.

Inductive carrier (n : nat) := segment (b : term n) | cut.
Arguments segment {n}.
Arguments cut {n}.
Definition domain {n} (c : carrier n) (x : term n) :=
  match c with segment b => Order.member x b | cut => Selector.good x end.
Definition lift {n} (c : carrier n) : carrier (S n) :=
  match c with segment b => segment (trename fsucc b) | cut => cut end.

Lemma zero_cut {n} G : @derives n G (domain cut zero).
Proof. exact (Standard.all_standard n G 0). Qed.
Print Assumptions zero_at_level.
Print Assumptions zero_cut.
