(** Proof-relevant certificates for the original functional Robinson rules.
    Logical constructors carry their actual source formulas and terms. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
Import ListNotations FirstOrder FunctionalSyntax.

Inductive axiom {n} : formula n -> Type :=
| ax_add m k : axiom (equal (addition (numeral m) (numeral k)) (numeral (m+k)))
| ax_mul m k : axiom (equal (multiplication (numeral m) (numeral k)) (numeral (m*k)))
| ax_neq m k : m <> k -> axiom (neg (equal (numeral m) (numeral k)))
| ax_bound k : axiom (universal (implication (less_equal (variable fzero) (numeral k))
    (flat_disjunction (map (fun i => equal (variable fzero) (numeral i)) (seq 0 (S k))))))
| ax_compare k : axiom (universal (flat_disjunction
    [less_equal (variable fzero) (numeral k); less_equal (numeral k) (variable fzero)])).

Inductive derives : forall n, list (formula n) -> formula n -> Type :=
| hypothesis n Γ A : In A Γ -> derives n Γ A
| theory n Γ A : axiom A -> derives n Γ A
| implication_intro n Γ A B : derives n (A::Γ) B -> derives n Γ (implication A B)
| implication_elim n Γ A B : derives n Γ (implication A B) -> derives n Γ A -> derives n Γ B
| conjunction_intro n Γ A B : derives n Γ A -> derives n Γ B -> derives n Γ (conjunction A B)
| conjunction_left n Γ A B : derives n Γ (conjunction A B) -> derives n Γ A
| conjunction_right n Γ A B : derives n Γ (conjunction A B) -> derives n Γ B
| disjunction_left n Γ A B : derives n Γ A -> derives n Γ (disjunction A B)
| disjunction_right n Γ A B : derives n Γ B -> derives n Γ (disjunction A B)
| disjunction_elim n Γ A B C : derives n Γ (disjunction A B) ->
    derives n (A::Γ) C -> derives n (B::Γ) C -> derives n Γ C
| universal_intro n Γ A : derives (S n) (map (frename fsucc) Γ) A -> derives n Γ (universal A)
| universal_elim n Γ A t : derives n Γ (universal A) -> derives n Γ (instantiate A t)
| existential_intro n Γ A t : derives n Γ (instantiate A t) -> derives n Γ (existential A)
| existential_elim n Γ A B : derives n Γ (existential A) ->
    derives (S n) (A :: map (frename fsucc) Γ) (frename fsucc B) -> derives n Γ B
| classical n Γ A : derives n Γ (neg (neg A)) -> derives n Γ A
| equality_refl n Γ t : derives n Γ (equal t t)
| equality_replace n Γ (A : formula (S n)) t u :
    derives n Γ (equal t u) -> derives n Γ (instantiate A t) -> derives n Γ (instantiate A u).
Arguments derives {n} Γ A.


Definition realize_axiom {n A} (p:@axiom n A) : FunctionalSyntax.axiom A.
Proof. destruct p; constructor; assumption. Defined.

Theorem replay {n G A} (p:@derives n G A) : FunctionalSyntax.derives G A.
Proof.
 induction p; [now apply FunctionalSyntax.hypothesis|apply FunctionalSyntax.theory, realize_axiom; assumption|..];
 eauto using FunctionalSyntax.derives.
Qed.

Lemma weakening {n} G (A:formula n) : derives G A -> forall J,
 (forall B, In B G -> In B J) -> derives J A.
Proof.
  intro H. induction H; intros Δ Hin.
  - apply hypothesis, Hin. assumption.
  - apply theory. assumption.
  - apply implication_intro, IHderives. intros C [<-|HC]; [left; reflexivity |right; auto].
  - eapply implication_elim; [apply IHderives1 |apply IHderives2]; exact Hin.
  - apply conjunction_intro; [apply IHderives1 |apply IHderives2]; exact Hin.
  - eapply conjunction_left, IHderives. exact Hin.
  - eapply conjunction_right, IHderives. exact Hin.
  - apply disjunction_left, IHderives. exact Hin.
  - apply disjunction_right, IHderives. exact Hin.
  - eapply disjunction_elim.
    + apply IHderives1. exact Hin.
    + apply IHderives2. intros D [<-|HD]; [left; reflexivity |right; auto].
    + apply IHderives3. intros D [<-|HD]; [left; reflexivity |right; auto].
  - apply universal_intro, IHderives. intros C HC.
    apply in_map_iff in HC. destruct HC as [D [<- HD]]. apply in_map. auto.
  - eapply universal_elim, IHderives. exact Hin.
  - eapply existential_intro, IHderives. exact Hin.
  - eapply existential_elim; [apply IHderives1; exact Hin |apply IHderives2].
    intros C [<-|HC]; [left; reflexivity |right].
    apply in_map_iff in HC. destruct HC as [D [<- HD]]. apply in_map. auto.
  - apply classical, IHderives. exact Hin.
  - apply equality_refl.
  - eapply equality_replace; [apply IHderives1 |apply IHderives2]; exact Hin.
Defined.
Lemma source_ex_falso {n} Γ (A : formula n) : derives Γ falsity -> derives Γ A.
Proof.
  intro H. apply classical, implication_intro.
  eapply weakening; [exact H |]. intros B HB. right. exact HB.
Defined.

Print Assumptions replay.
