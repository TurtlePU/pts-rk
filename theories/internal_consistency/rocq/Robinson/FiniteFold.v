(** Finite case analysis in the project's classical functional R source calculus. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
Import ListNotations FirstOrder FunctionalSyntax.

Lemma under {n} Γ (A B : formula n) : derives Γ A -> derives (B :: Γ) A.
Proof. intros H; eapply weakening; [exact H|intros; now right]. Qed.

Lemma here_rule {n} Γ (A : formula n) : derives (A :: Γ) A.
Proof. apply hypothesis; now left. Qed.

Lemma flat_absurd {n} Γ (xs : list (formula n)) :
  derives Γ (flat_disjunction xs) ->
  (forall A, In A xs -> derives Γ (neg A)) -> derives Γ falsity.
Proof.
  induction xs as [|A xs IH]; intros H N; [exact H|].
  apply IH; [eapply implication_elim; [exact H|apply N; now left]|].
  intros; apply N; now right.
Qed.

Theorem flat_cases {n} Γ (xs : list (formula n)) B :
  derives Γ (flat_disjunction xs) ->
  (forall A, In A xs -> derives (A :: Γ) B) -> derives Γ B.
Proof.
  intros H F; apply classical, implication_intro.
  eapply flat_absurd; [apply under; exact H|].
  intros A HA; apply implication_intro.
  eapply implication_elim; [apply under, here_rule|].
  eapply weakening; [apply F; exact HA|].
  intros C [<-|HC]; [now left|right; now right].
Qed.

Lemma subst_numeral {m n} (s : Fin m -> term n) i : tsubst s (numeral i) = numeral i.
Proof. induction i; cbn; congruence. Qed.
Lemma rename_numeral {m n} (r : Fin m -> Fin n) i : trename r (numeral i) = numeral i.
Proof. induction i; cbn; congruence. Qed.
Lemma instance_shift_term {n} (u t : term n) :
  tsubst (fin_match u variable) (trename fsucc t) = t.
Proof. induction t; cbn; congruence. Qed.

Lemma eq_sym_rule {n} Γ (t u : term n) : derives Γ (equal t u) -> derives Γ (equal u t).
Proof.
  intro H. pose (A := equal (variable fzero) (trename fsucc t)).
  replace (equal u t) with (instantiate A u) by
    (unfold A, instantiate; cbn; now rewrite instance_shift_term).
  eapply equality_replace; [exact H|].
  unfold A, instantiate; cbn; rewrite instance_shift_term; apply equality_refl.
Qed.

Definition choices {n} (t : term n) xs := flat_disjunction (map (fun i => equal t (numeral i)) xs).
Lemma subst_choices {m n} (s : Fin m -> term n) t xs :
  fsubst s (choices t xs) = choices (tsubst s t) xs.
Proof. induction xs as [|i xs IH]; [reflexivity|].
  change (implication (neg (equal (tsubst s t) (tsubst s (numeral i)))) (fsubst s (choices t xs)) =
          implication (neg (equal (tsubst s t) (numeral i))) (choices (tsubst s t) xs)).
  now rewrite subst_numeral, IH. Qed.

Theorem list_cases {n} Γ (t : term n) xs B :
  derives Γ (choices t xs) ->
  (forall i, In i xs -> derives (equal t (numeral i) :: Γ) B) -> derives Γ B.
Proof. intros H F; eapply flat_cases; [exact H|].
  intros A HA; apply in_map_iff in HA as [i [<- Hi]]; now apply F. Qed.

Theorem bound_cases {n} Γ b (t : term n) B :
  derives Γ (less_equal t (numeral b)) ->
  (forall i, i <= b -> derives (equal t (numeral i) :: Γ) B) -> derives Γ B.
Proof.
  intros H F; apply (list_cases Γ t (seq 0 (S b)) B).
  - pose proof (universal_elim n Γ _ t (theory n Γ _ (ax_bound b))) as R4.
    unfold instantiate in R4; change (derives Γ (implication
      (less_equal t (tsubst (fin_match t variable) (numeral b)))
      (fsubst (fin_match t variable) (choices (variable fzero) (seq 0 (S b)))))) in R4.
    rewrite subst_numeral, subst_choices in R4. exact (implication_elim _ _ _ _ R4 H).
  - intros i Hi; apply F; apply in_seq in Hi; lia.
Qed.

Theorem bound_instance {n} Γ b (t : term n) (A : formula (S n)) :
  derives Γ (less_equal t (numeral b)) ->
  (forall i, i <= b -> derives Γ (instantiate A (numeral i))) ->
  derives Γ (instantiate A t).
Proof.
  intros H F; apply (bound_cases Γ b t); [exact H|].
  intros i Hi; eapply equality_replace; [apply eq_sym_rule, here_rule|].
  apply under, F; exact Hi.
Qed.

Lemma above_bound {n} Γ i b : b < i -> @derives n Γ (neg (less_equal (numeral i) (numeral b))).
Proof.
  intros Hib; apply implication_intro; eapply bound_cases; [apply here_rule|].
  intros j Hj; apply (implication_elim _ _ (equal (numeral i) (numeral j))); [apply theory, ax_neq; lia|apply here_rule].
Qed.

Theorem numeral_order {n} Γ i b : i <= b -> @derives n Γ (less_equal (numeral i) (numeral b)).
Proof.
  intros Hib. pose proof (universal_elim n Γ _ (numeral i) (theory n Γ _ (ax_compare b))) as R5.
  unfold instantiate in R5; cbn [fsubst flat_disjunction fold_right neg tsubst fin_match] in R5.
  rewrite subst_numeral in R5.
  apply (flat_cases Γ [less_equal (numeral i) (numeral b); less_equal (numeral b) (numeral i)]);
    [exact R5|].
  intros A [<-|[<-|[]]]; [apply here_rule|].
  destruct (Nat.eq_dec i b) as [->|Hne]; [apply here_rule|].
  apply source_ex_falso; apply (implication_elim _ _ (less_equal (numeral b) (numeral i))); [apply above_bound; lia|apply here_rule].
Qed.

Print Assumptions flat_cases.
Print Assumptions list_cases.
Print Assumptions bound_cases.
Print Assumptions bound_instance.
Print Assumptions above_bound.
Print Assumptions numeral_order.
