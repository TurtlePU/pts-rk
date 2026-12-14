(** Number equality admits substitution in arbitrary formulas, including
    impredicative formulas. Comprehension uses a predicate in Rocq Prop.
    No decision procedure for membership or for higher-order truth is used. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From FOL.Completeness Require Import TarskiCompleteness.
From Pi1Limits Require RelativeFOL RelativeR SecondOrderNumbers.
Import SecondOrderNumbers.
Unset Implicit Arguments.
#[local] Existing Instance functions.
#[local] Existing Instance predicates.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.

Definition keep (slot : nat) i := match i with 0 => slot | S j => S (S j) end.
Definition insert slot (p : form) := Core.subst_form (fun i => var (keep slot i)) p.
Definition comprehension (p : form) :=
  ex_set (all_num (iff_ (mem (var 0) (var 1)) (insert 0 p))).
Definition replace_number (p : form) :=
  all_num (all_num (arr (eqn (var 0) (var 1)) (arr (insert 1 p) (insert 0 p)))).
Definition induction := all_set
  (arr (mem z (var 0))
     (arr (all_num (arr (mem (var 0) (var 1)) (mem (s (var 0)) (var 1))))
          (all_num (mem (var 0) (var 1))))).
Definition add (a b : term) := app plus (two a b).
Definition mul (a b : term) := app times (two a b).
Definition n0 := var 0.
Definition n1 := var 1.
Inductive axiom : form -> Prop :=
| sets_exist p : axiom (comprehension p)
| number_substitution p : axiom (replace_number p)
| number_induction : axiom induction
| zero_number : axiom (Core.atom number (one z))
| next_number : axiom (all_num (Core.atom number (one (s n0))))
| sum_number : axiom (all_num (all_num (Core.atom number (one (add n0 n1)))))
| product_number : axiom (all_num (all_num (Core.atom number (one (mul n0 n1)))))
| reflexivity : axiom (all_num (eqn n0 n0))
| zero_distinct : axiom (all_num (neg (eqn (s n0) z)))
| injective : axiom (all_num (all_num (arr (eqn (s n0) (s n1)) (eqn n0 n1))))
| sum_zero : axiom (all_num (eqn (add n0 z) n0))
| sum_next : axiom (all_num (all_num (eqn (add n1 (s n0)) (s (add n1 n0)))))
| product_zero : axiom (all_num (eqn (mul n0 z) z))
| product_next : axiom (all_num (all_num (eqn (mul n1 (s n0)) (add (mul n1 n0) n1))))
| generalize p : axiom p -> axiom (Core.quant Core.FragmentSyntax.All p).

Section Model.
Variable B : Prop.
Variable check : test.
Local Abbreviation r := (reads B check).
Local Abbreviation J := (RelativeR.J B).

Lemma insert_at p u x v i :
  r (push u (push x v)) (insert i p) <->
  r (push ((push u (push x v)) i) v) p.
Proof.
  unfold insert. rewrite lifted. apply RelativeFOL.ext.
  intros [|j]; reflexivity.
Qed.
Lemma comprehension_valid p v : r v (comprehension p).
Proof.
  apply exists_set, RelativeR.unit. exists (fun n => r (push (num n) v) p).
  apply numbers. intro n. rewrite same, insert_at.
  change (J (r (push (num n) v) p) <-> r (push (num n) v) p).
  split; [apply stable|apply RelativeR.unit].
Qed.
Lemma substitution_valid p v : r v (replace_number p).
Proof.
  apply numbers; intro x; apply numbers; intro y.
  intros eqv px. apply insert_at in px. apply insert_at.
  apply stable. intro deny. apply eqv. intros eqn.
  change (y=x) in eqn. subst y. apply deny. exact px.
Qed.
Lemma induction_valid v : r v induction.
Proof.
  apply sets. intros P base step. apply numbers. intro n.
  change (J (P n)). induction n as [|n ih]; [exact base|].
  apply (proj1 (numbers B check _ _) step n). exact ih.
Qed.
Theorem sound p (old : axiom p) v : r v p.
Proof.
  revert v. induction old; intro v.
  - apply comprehension_valid.
  - apply substitution_valid.
  - apply induction_valid.
  - apply RelativeR.unit; exact I.
  - apply numbers; intro x; apply RelativeR.unit; exact I.
  - apply numbers; intro x; apply numbers; intro y; apply RelativeR.unit; exact I.
  - apply numbers; intro x; apply numbers; intro y; apply RelativeR.unit; exact I.
  - apply numbers; intro x; apply RelativeR.unit; reflexivity.
  - apply numbers; intros x eqv. apply eqv. discriminate.
  - apply numbers; intro x; apply numbers; intros y eqv reject.
    apply eqv. intro e. apply reject. change (S y=S x) in e. now injection e.
  - apply numbers; intro x; apply RelativeR.unit. exact (Nat.add_0_r x).
  - apply numbers; intro x; apply numbers; intro y; apply RelativeR.unit. exact (Nat.add_succ_r x y).
  - apply numbers; intro x; apply RelativeR.unit. exact (Nat.mul_0_r x).
  - apply numbers; intro x; apply numbers; intro y; apply RelativeR.unit. exact (Nat.mul_succ_r x y).
  - intro x. apply IHold.
Qed.
End Model.
Print Assumptions comprehension_valid.
Print Assumptions induction_valid.
Print Assumptions sound.
