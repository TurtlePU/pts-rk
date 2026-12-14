(** Bounded universal introduction from every numeral instance, with arbitrary
    free parameters. The only case split on the bound variable is R4. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From UniformLogic Require Branch.
Import ListNotations FirstOrder FunctionalSyntax.

Local Lemma lift_rename {a b} (r : Fin a -> Fin b) t :
 trename (weak r) (trename fsucc t) = trename fsucc (trename r t).
Proof. induction t; cbn; congruence. Qed.

Local Lemma term_square {a b c d} (s : Fin a -> term b) (r : Fin b -> Fin d)
 (q : Fin a -> Fin c) (u : Fin c -> term d)
 (square : forall i, trename r (s i) = u (q i)) t :
 trename r (tsubst s t) = tsubst u (trename q t).
Proof. induction t; cbn; congruence. Qed.
Local Lemma formula_square {a} (P : formula a) :
 forall b c d (s : Fin a -> term b) (r : Fin b -> Fin d)
  (q : Fin a -> Fin c) (u : Fin c -> term d),
 (forall i, trename r (s i) = u (q i)) ->
 frename r (fsubst s P) = fsubst u (frename q P).
Proof.
 induction P; intros b c d s r q u square; cbn; f_equal; auto using term_square.
 all: apply IHP; intro i; dependent elimination i; [reflexivity|].
 all: cbn [weak lift_sub fin_match]; now rewrite lift_rename,square.
Qed.
Lemma shift_instance {n} (P : formula (S n)) i :
 frename fsucc (instantiate P (numeral i)) =
 instantiate (frename (weak fsucc) P) (numeral i).
Proof.
 unfold instantiate; apply formula_square; intro j; dependent elimination j;
 [apply rename_numeral|reflexivity].
Qed.

Definition all_bounded {n} (P : formula (S n)) (b : term n) :=
 universal (implication (less_equal (variable fzero) (trename fsucc b)) P).
Lemma read {n} G (P : formula (S n)) b t :
 derives G (all_bounded P b) -> derives G (less_equal t b) -> derives G (instantiate P t).
Proof.
 intros all fit. pose proof (universal_elim _ _ _ t all) as at_t.
 unfold instantiate in at_t; cbn [fsubst tsubst fin_match] in at_t.
 rewrite instance_shift_term in at_t. exact (implication_elim _ _ _ _ at_t fit).
Qed.

Local Lemma discharge {n} (xs : list (formula n)) : forall G A,
 (forall p, In p xs -> derives G p) -> derives (xs ++ G) A -> derives G A.
Proof.
 induction xs as [|p ps ih]; intros G A inputs proof; [exact proof|].
 eapply implication_elim; [apply ih; [intros;apply inputs;now right|apply implication_intro;exact proof]
 |apply inputs;now left].
Qed.
Theorem standard {n} G (P : formula (S n)) m :
 (forall i, i <= m -> derives G (instantiate P (numeral i))) ->
 derives G (all_bounded P (numeral m)).
Proof.
 intro verified.
 set (xs := map (fun i => instantiate P (numeral i)) (seq 0 (S m))).
 apply (discharge xs); [intros p hp;apply in_map_iff in hp as (i & <- & hi);
   apply verified;apply in_seq in hi;lia|].
 apply universal_intro,implication_intro.
 rewrite rename_numeral.
 apply (bound_cases _ m (variable fzero)); [apply here_rule|].
 intros i hi. rewrite <- (Branch.open_fresh P).
 eapply equality_replace; [apply eq_sym_rule,here_rule|].
 rewrite <- shift_instance. apply hypothesis;right;right;apply in_map.
 apply in_or_app;left;apply in_map_iff;exists i;split;[reflexivity|apply in_seq;lia].
Qed.
