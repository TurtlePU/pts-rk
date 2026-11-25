(** Stage/input comparison for the existing numerical execution envelopes.
    Input caps must be positive, as already required by inputs_bounded.
    At cap zero the initial application envelope is positive, whereas its
    successor is zero; unrestricted stage monotonicity would be false.
    These lemmas are numerical only: no native admission or tower-cut
    closure follows from them. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import PositiveNormalizationExecutionEnvelope.

Module PositiveNormalizationEnvelopeOrder.
Import PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope.

Definition positive_le (f g : nat -> nat) := forall x, 1 <= x -> f x <= g x.

Lemma iterate_positive_le f g : inflationary f -> monotone g ->
  positive_le f g -> forall k x, 1 <= x -> iterate f k x <= iterate g k x.
Proof.
  intros HF HG HFG k; induction k; intros x HX; cbn [iterate]; [lia |].
  eapply Nat.le_trans.
  - apply HFG. pose proof (iterate_inflation f HF k x); lia.
  - apply HG. now apply IHk.
Qed.

Lemma sub_step_positive_le f g : positive_le f g ->
  positive_le (sub_step f) (sub_step g).
Proof.
  intros H x HX; unfold sub_step. apply local_mono, Nat.add_le_mono_l.
  apply H. pose proof (local_inflation x); lia.
Qed.

Lemma substitution_budget_positive_le f g : monotone g -> positive_le f g ->
  positive_le (substitution_budget f) (substitution_budget g).
Proof.
  intros HG HFG x HX; unfold substitution_budget.
  apply iterate_positive_le; [apply sub_step_inflation | now apply sub_step_mono |
    now apply sub_step_positive_le | exact HX].
Qed.

Lemma application_precise_positive_le f g : positive_le f g ->
  forall k x, 1 <= x -> application_precise f k x <= application_precise g k x.
Proof.
  intros H k x HX; unfold application_precise.
  apply iterate_mono; [apply local_mono |].
  apply Nat.add_le_mono_l, H.
  pose proof (iterate_inflation primitive_envelope local_inflation (2*k) x); lia.
Qed.

Lemma application_budget_positive_le f g : positive_le f g ->
  positive_le (application_budget f) (application_budget g).
Proof. intros H x HX; unfold application_budget; now apply application_precise_positive_le. Qed.

Lemma rejected_application_le f : positive_le rejected_budget (application_budget f).
Proof.
  intros x HX; unfold rejected_budget, application_budget, application_precise.
  eapply Nat.le_trans with (m := iterate primitive_envelope (2*x) x).
  - change (iterate primitive_envelope 2 x <= iterate primitive_envelope (2*x) x).
    apply iterate_steps; [apply local_inflation | lia].
  - eapply Nat.le_trans with
      (m := iterate primitive_envelope (2*x) x + f (iterate primitive_envelope (2*x) x));
      [lia | apply iterate_inflation, local_inflation].
Qed.

Theorem numerical_budgets_stage_step r :
  positive_le (application_envelope r) (application_envelope (S r)) /\
  positive_le (substitution_envelope r) (substitution_envelope (S r)).
Proof.
  induction r as [|r [HA HS]].
  - change (positive_le rejected_budget
      (application_budget (substitution_budget rejected_budget)) /\
      positive_le (substitution_budget rejected_budget)
        (substitution_budget (application_budget (substitution_budget rejected_budget)))).
    split; [apply rejected_application_le |].
    apply substitution_budget_positive_le; [|apply rejected_application_le].
    apply application_budget_mono, substitution_budget_mono, rejected_budget_mono.
  - assert (HAP : positive_le (application_envelope (S r))
        (application_envelope (S (S r)))).
    { change (positive_le (application_budget (substitution_envelope r))
        (application_budget (substitution_envelope (S r)))).
      now apply application_budget_positive_le. }
    split; [exact HAP |].
    change (positive_le (substitution_budget (application_envelope (S r)))
      (substitution_budget (application_envelope (S (S r))))).
    apply substitution_budget_positive_le; [|exact HAP].
    exact (proj1 (numerical_budgets_monotone (S (S r)))).
Qed.

Theorem numerical_budgets_stage_mono r q : r <= q ->
  positive_le (application_envelope r) (application_envelope q) /\
  positive_le (substitution_envelope r) (substitution_envelope q).
Proof.
  intro H; induction H.
  - split; intros x HX; lia.
  - destruct IHle as [HA HS]; destruct (numerical_budgets_stage_step m) as [HAP HSP].
    split; intros x HX; eapply Nat.le_trans; [now apply HA | now apply HAP |
      now apply HS | now apply HSP].
Qed.

Theorem application_envelope_domination r q s t :
  r <= q -> 1 <= s -> s <= t ->
  application_envelope r s <= application_envelope q t.
Proof.
  intros HR HS HST; eapply Nat.le_trans.
  - exact (proj1 (numerical_budgets_stage_mono r q HR) s HS).
  - exact (proj1 (numerical_budgets_monotone q) s t HST).
Qed.

Theorem substitution_envelope_domination r q s t :
  r <= q -> 1 <= s -> s <= t ->
  substitution_envelope r s <= substitution_envelope q t.
Proof.
  intros HR HS HST; eapply Nat.le_trans.
  - exact (proj2 (numerical_budgets_stage_mono r q HR) s HS).
  - exact (proj2 (numerical_budgets_monotone q) s t HST).
Qed.

End PositiveNormalizationEnvelopeOrder.
Print Assumptions PositiveNormalizationEnvelopeOrder.numerical_budgets_stage_mono.
Print Assumptions PositiveNormalizationEnvelopeOrder.application_envelope_domination.
Print Assumptions PositiveNormalizationEnvelopeOrder.substitution_envelope_domination.
