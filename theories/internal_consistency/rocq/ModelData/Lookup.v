(** Lookup in functional R. Only the four parameters vary in the formula. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates GroundLogic RowProof.
From Uniform Require Validation.
From UniformTarget Require Cut.
From ModelData Require Table.
Import ListNotations FirstOrder FunctionalSyntax.

Definition slots {X} (base c b x y : X) i :=
  match i with 0 => x | 1 => y | 2 => c | 3 => b | _ => base end.
Definition template := Certificates.row (V 2) (V 3) (V 0) (V 1).
Definition row {n} (c b x y : term n) := fm (slots zero c b x y) template.
Definition literal {n} (bit : bool) (A : formula n) := if bit then A else neg A.

Lemma row_sub {m n} (s : Fin m -> term n) c b x y :
  fsubst s (row c b x y) = row (tsubst s c) (tsubst s b) (tsubst s x) (tsubst s y).
Proof. apply fm_sub; intros [|[|[|[|i]]]]; reflexivity. Qed.

Lemma row_ren {m n} (f : Fin m -> Fin n) c b x y :
  frename f (row c b x y) = row (trename f c) (trename f b) (trename f x) (trename f y).
Proof. apply Cut.template_ren; intros [|[|[|[|i]]]]; reflexivity. Qed.

Theorem at_numerals {n} G c b i j :
  let A := @row n (numeral c) (numeral b) (numeral i) (numeral j) in
  (Validation.entry c b i j -> derives G A) /\
  (~Validation.entry c b i j -> derives G (neg A)).
Proof.
  cbn zeta. pose (v := slots 0 c b i j).
  assert (view : @row n (numeral c) (numeral b) (numeral i) (numeral j) = fm (names v) template).
  { apply fm_ext; intros [|[|[|[|s]]]]; reflexivity. }
  rewrite view. split; intro H.
  - apply RowProof.yes; try discriminate; try stable; exact H.
  - apply RowProof.no; try discriminate; try stable; exact H.
Qed.

Definition cell {n} k test (x y : term n) :=
  row (numeral (Table.period k)) (numeral (Table.payload k test)) x y.

Lemma ground {n} G k test i j (I : i < Table.size k) (J : j < Table.size k) :
  @derives n G (literal (test i j) (cell k test (numeral i) (numeral j))).
Proof.
  destruct (test i j) eqn:E.
  - apply (proj1 (at_numerals _ _ _ _ _)), (proj2 (Table.read k test i j I J)), E.
  - apply (proj2 (at_numerals _ _ _ _ _)). intro D.
    apply (proj1 (Table.read k test i j I J)) in D. congruence.
Qed.

Lemma move {n} G bit (c b x y u v : term n) :
  derives G (equal x u) -> derives G (equal y v) ->
  derives G (literal bit (row c b x y)) -> derives G (literal bit (row c b u v)).
Proof.
  intros X Y proof.
  assert (at_x : forall t, instantiate
      (literal bit (row (trename fsucc c) (trename fsucc b) (variable fzero) (trename fsucc y))) t =
      literal bit (row c b t y)).
  { intros t; destruct bit; unfold literal,instantiate,neg; cbn [fsubst];
      rewrite row_sub, !instance_shift_term; reflexivity. }
  assert (at_y : forall t, instantiate
      (literal bit (row (trename fsucc c) (trename fsucc b) (trename fsucc u) (variable fzero))) t =
      literal bit (row c b u t)).
  { intros t; destruct bit; unfold literal,instantiate,neg; cbn [fsubst];
      rewrite row_sub, !instance_shift_term; reflexivity. }
  rewrite <- at_y. eapply equality_replace; [exact Y|].
  rewrite at_y, <- at_x. eapply equality_replace; [exact X|now rewrite at_x].
Qed.

(** The two bounds are independent. In each branch the caller receives both
    numeral equalities and a deduction about its original terms. *)
Theorem bounded {n} G k test (x y : term n) (A : formula n)
    (X : derives G (less_equal x (numeral (Table.top k))))
    (Y : derives G (less_equal y (numeral (Table.top k))))
    (use : forall i j, i < Table.size k -> j < Table.size k ->
      let C := equal y (numeral j) :: equal x (numeral i) :: G in
      derives C (literal (test i j) (cell k test x y)) -> derives C A) :
  derives G A.
Proof.
  apply (bound_cases G (Table.top k) x A X); intros i I.
  apply (bound_cases _ (Table.top k) y A (under _ _ _ Y)); intros j J.
  apply Table.top_spec in I,J. apply (use i j I J).
  apply (move _ _ _ _ (numeral i) (numeral j)).
  - apply eq_sym_rule, under, here_rule.
  - apply eq_sym_rule, here_rule.
  - exact (ground _ k test i j I J).
Qed.

Print Assumptions at_numerals.
Print Assumptions row_ren.
Print Assumptions row_sub.
Print Assumptions ground.
Print Assumptions bounded.
