(** A support-only invariant is not closed under the actual classifier
    reconstruction: rank-zero accepted inputs with support one have outputs
    requiring arbitrarily large support. This does not refute a bound that
    depends on source size, nor the existence of shorter classifiers. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateConversionBounds CertificateParallelSpans CertificateSpanBudget
  CertificatePackets CertificateClassifier CertificateClassifierErasure
  CertificateRenaming CertificateSubstitution CertificateRankBounds.

Module CertificateBudgetObstruction.
Import NativeProofCodes.NativeProofCodes
  CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelSpans.CertificateParallelSpans
  CertificateSpanBudget.CertificateSpanBudget
  CertificatePackets.CertificatePackets CertificateClassifier.CertificateClassifier
  CertificateRenaming.CertificateRenaming CertificateSubstitution.CertificateSubstitution
  CertificateRankBounds.CertificateRankBounds RankEstimate.

Lemma span_zero n (t u : Term nat n) : span 0 t u -> t = u.
Proof.
  intros [v [HT HU]]; dependent elimination HT; dependent elimination HU; reflexivity.
Qed.

(** Each nontrivial raw conversion costs at least one retained round, even
    when a sequence of conversions eventually returns to its initial type. *)
Fixpoint floor_budget {n} (p : Certificate n) : nat :=
  match p with
  | SortRule _ | VariableRule _ _ => 0
  | ProductRule _ _ _ _ p q | AbstractionRule _ _ _ _ p q |
      ApplicationRule _ _ _ _ p q => Nat.max (floor_budget p) (floor_budget q)
  | ConversionRule _ A B _ p q _ =>
      Nat.max ((if term_eqb A B then 0 else 1) + floor_budget p) (floor_budget q)
  end.

Theorem support_floor n (p : Certificate n) : forall R,
  supported p R -> floor_budget p <= R.
Proof.
  induction p; intros R HP; cbn [supported floor_budget] in *; try lia;
    try solve [destruct HP; specialize (IHp1 R H); specialize (IHp2 R H0); lia].
  destruct HP as [k [HK [HP [HQ HE]]]].
  specialize (IHp1 (R-k) HP); specialize (IHp2 R HQ).
  destruct (term_eqb t0 t1) eqn:E; [lia |].
  assert (0 < k).
  { destruct k; [|lia]; apply span_zero in HE; subst t1.
    rewrite (proj2 (term_eqb_correct t0 t0) eq_refl) in E; discriminate. }
  lia.
Qed.

Definition delayed_sort n : Term nat n := app (lam (𝓤 0) (var fzero)) (𝓤 0).
Definition sort_choice n (b : bool) : Term nat n := if b then delayed_sort n else 𝓤 0.
Definition delay_step n : EqualityCode n := Reduce (Contract (𝓤 0) (var fzero) (𝓤 0)).
Definition sort_proof n (b : bool) : Certificate n :=
  if b then ApplicationRule (lam (𝓤 0) (var fzero)) (𝓤 0) (𝓤 0) (𝓤 0)
    (AbstractionRule (𝓤 0) (var fzero) (𝓤 0) 0 (SortRule 0) (VariableRule fzero (𝓤 0)))
    (SortRule 0)
  else SortRule 0.
Definition variable_as_sort n (b : bool) : Certificate (S n) :=
  if b then ConversionRule (var fzero) (delayed_sort (S n)) (𝓤 0) 0
    (VariableRule fzero (delayed_sort (S n))) (SortRule 0) (delay_step (S n))
  else VariableRule fzero (𝓤 0).
Definition switch_variable n b : Certificate (S n) :=
  ConversionRule (var fzero) (sort_choice (S n) b) (sort_choice (S n) (negb b)) 0
    (VariableRule fzero (sort_choice (S n) b)) (sort_proof (S n) (negb b))
    (if b then delay_step (S n) else Symmetry (delay_step (S n))).
Definition identity_type n : Term nat (S n) := Π (var fzero) (var (fsucc fzero)).

Fixpoint loop k n b : Certificate (S n) :=
  match k with
  | 0 => AbstractionRule (var fzero) (var fzero) (var (fsucc fzero)) 0
      (variable_as_sort n b) (VariableRule fzero (var (fsucc fzero)))
  | S k =>
      let child := loop k (S n) (negb b) in
      let f := lam (sort_choice (S n) (negb b)) (subject child) in
      ApplicationRule f (var fzero) (sort_choice (S n) (negb b)) (identity_type (S n))
        (AbstractionRule (sort_choice (S n) (negb b)) (subject child) (identity_type (S n)) 0
          (sort_proof (S n) (negb b)) child) (switch_variable n b)
  end.

Lemma sort_proof_checked n (G : Ctx nat n) b :
  check G (sort_proof n b) = true /\ matches (sort_proof n b) (sort_choice n b) (𝓤 0).
Proof. destruct b; repeat split; reflexivity. Qed.
Lemma loop_type k n b : type (loop k n b) = identity_type n.
Proof. destruct k; reflexivity. Qed.
Lemma loop_checked k : forall n (G : Ctx nat n) b,
  check (G & sort_choice n b) (loop k n b) = true.
Proof.
  induction k; intros n G b.
  - destruct b; reflexivity.
  - cbn [loop check].
    rewrite IHk.
    destruct (sort_proof_checked _ (G & sort_choice n b) (negb b)) as [HC HM].
    rewrite HC; apply matchesb_correct in HM; rewrite HM.
    assert (HM' : matchesb (loop k (S n) (negb b))
      (subject (loop k (S n) (negb b))) (identity_type (S n)) = true).
    { apply matchesb_correct; split; [reflexivity | apply loop_type]. }
    rewrite HM'; destruct b; cbn [negb switch_variable sort_choice sort_proof check];
      repeat rewrite andb_true_iff; repeat split; try reflexivity;
      apply matchesb_correct; split; reflexivity.
Qed.

Definition closed_example k : Certificate 0 :=
  ApplicationRule (lam (𝓤 0) (subject (loop k 0 false))) (𝓤 0) (𝓤 0) (identity_type 0)
    (AbstractionRule (𝓤 0) (subject (loop k 0 false)) (identity_type 0) 0
      (SortRule 0) (loop k 0 false)) (SortRule 0).
Lemma closed_example_checked k : check ε (closed_example k) = true.
Proof.
  pose proof (loop_checked k 0 ε false) as HC; cbn [sort_choice] in HC.
  cbn [closed_example check]; rewrite HC.
  assert (HM : matchesb (loop k 0 false) (subject (loop k 0 false)) (identity_type 0) = true).
  { apply matchesb_correct; split; [reflexivity | apply loop_type]. }
  rewrite HM; repeat rewrite andb_true_iff; repeat split; try reflexivity;
    apply matchesb_correct; split; reflexivity.
Qed.

Lemma loop_budget k : forall n b, raw_budget (loop k n b) <= 1.
Proof.
  induction k; intros n b.
  - destruct b; cbn [loop variable_as_sort raw_budget delay_step rounds]; lia.
  - cbn [loop raw_budget]; specialize (IHk (S n) (negb b)); destruct b;
      cbn [negb switch_variable sort_choice sort_proof raw_budget rounds delay_step] in *; lia.
Qed.
Theorem source_supported k : supported (closed_example k) 1.
Proof.
  eapply supported_mono; [apply checked_supported with (G := ε), closed_example_checked |].
  cbn [closed_example raw_budget]; pose proof (loop_budget k 0 false); lia.
Qed.

Definition classifier_output k :=
  raw (projT2 (reconstruct (closed_example k) ε empty_context (closed_example_checked k))).

Lemma classifier_output_erases k : classifier_output k =
  snd (CertificateClassifierErasure.execute (closed_example k) ε
    (CertificateClassifierErasure.environment empty_context)).
Proof.
  exact (f_equal snd (CertificateClassifierErasure.reconstruct_erases 0
    (closed_example k) ε empty_context (closed_example_checked k))).
Qed.

Fixpoint casts k n (b : bool) (t : Term nat n) (p : Certificate n) : Certificate n :=
  match k with
  | 0 => if b then ConversionRule t (delayed_sort n) (𝓤 0) 0 p (SortRule 0) (delay_step n) else p
  | S k => casts k n (negb b) t
      (ConversionRule t (sort_choice n b) (sort_choice n (negb b)) 0 p (sort_proof n (negb b))
        (if b then delay_step n else Symmetry (delay_step n)))
  end.

Lemma casts_floor k : forall n b t p, k + floor_budget p <= floor_budget (casts k n b t p).
Proof.
  induction k; intros n b t p; cbn [casts]; [destruct b; cbn [floor_budget delayed_sort term_eqb]; lia |].
  eapply Nat.le_trans; [|apply IHk]; destruct b;
    cbn [negb sort_choice delayed_sort floor_budget term_eqb sort_proof]; lia.
Qed.

Lemma casts_replace k : forall n b t p m s qs,
  replace_certificate (casts k n b t p) s qs =
  casts k m b (replace s t) (@replace_certificate n p m s qs).
Proof.
  induction k; intros n b t p m s qs.
  - destruct b; reflexivity.
  - cbn [casts]; rewrite IHk; destruct b; reflexivity.
Qed.
Lemma casts_rename k : forall n b t p m rho,
  rename_certificate (casts k n b t p) rho =
  casts k m b (rename rho t) (@rename_certificate n p m rho).
Proof.
  induction k; intros n b t p m rho.
  - destruct b; reflexivity.
  - cbn [casts]; rewrite IHk; destruct b; reflexivity.
Qed.

Definition classifier_loop n k b :=
  let p := casts k (S n) b (var fzero) (VariableRule fzero (sort_choice (S n) b)) in
  ProductRule (var fzero) (var (fsucc fzero)) 0 0 p (rename_certificate p fsucc).

Lemma execute_loop k : forall n b (G : Ctx nat n) H,
  CertificateClassifierErasure.execute (loop k n b) (G & sort_choice n b) H =
  (1,classifier_loop n k b).
Proof.
  induction k; intros n b G H.
  - destruct b; reflexivity.
  - cbn [loop CertificateClassifierErasure.execute]; rewrite IHk.
    unfold classifier_loop; cbn [CertificateClassifierErasure.parts snd replace_certificate].
    rewrite !casts_rename, !casts_replace; cbn [replace_certificate rename_certificate replace rename
      lift_certificates fin_match transpose weak]; unfold classifier_loop; cbn [casts].
    destruct b; reflexivity.
Qed.

Lemma classifier_output_shape k :
  let p := casts k 0 false (𝓤 0) (SortRule 0) in
  classifier_output k = ProductRule (𝓤 0) (𝓤 0) 0 0 p (rename_certificate p fsucc).
Proof.
  rewrite classifier_output_erases.
  cbn [closed_example CertificateClassifierErasure.execute].
  rewrite (execute_loop k 0 false ε); unfold classifier_loop.
  cbn [CertificateClassifierErasure.parts snd replace_certificate].
  rewrite !casts_rename, !casts_replace.
  cbn [replace_certificate rename_certificate replace rename lift_certificates fin_match transpose weak].
  reflexivity.
Qed.

Theorem classifier_budget_grows k R : supported (classifier_output k) R -> k <= R.
Proof.
  intro H; pose proof (support_floor _ _ _ H) as HF.
  rewrite classifier_output_shape in HF; cbn [floor_budget] in HF.
  pose proof (casts_floor k 0 false (𝓤 0) (SortRule 0)); cbn [floor_budget] in H0; lia.
Qed.

Lemma loop_subject_rank k : forall n b, maxRankLiteral (subject (loop k n b)) = 0.
Proof.
  induction k; intros n b; [reflexivity |].
  cbn [loop subject maxRankLiteral]; rewrite IHk; destruct b; reflexivity.
Qed.
Lemma loop_rank k : forall n b, certificate_rank (loop k n b) = 0.
Proof.
  induction k; intros n b.
  - destruct b; reflexivity.
  - cbn [loop certificate_rank maximum fold_right maxRankLiteral];
      rewrite loop_subject_rank, IHk; destruct b; reflexivity.
Qed.
Theorem source_rank_zero k : certificate_rank (closed_example k) = 0.
Proof.
  cbn [closed_example certificate_rank maximum fold_right maxRankLiteral];
    rewrite loop_subject_rank, loop_rank; reflexivity.
Qed.

Theorem no_uniform_classifier_budget R : exists p : Certificate 0,
  check ε p = true /\ certificate_rank p = 0 /\ supported p 1 /\
  forall HC, ~ supported (raw (projT2 (reconstruct p ε empty_context HC))) R.
Proof.
  exists (closed_example (S R)); split; [apply closed_example_checked |].
  split; [apply source_rank_zero | split; [apply source_supported | intros HC H]].
  replace HC with (closed_example_checked (S R)) in H by
    (apply Eqdep_dec.UIP_dec; decide equality).
  change (supported (classifier_output (S R)) R) in H.
  apply classifier_budget_grows in H; lia.
Qed.

(** The obstruction belongs to this reconstruction and invariant. There is
    a constant classifier for every member of the family, so the example is
    not a lower bound on all possible classifier constructions. *)
Definition short_classifier : Certificate 0 :=
  ProductRule (𝓤 0) (𝓤 0) 0 0 (SortRule 0) (SortRule 0).
Theorem short_classifier_checked k :
  check ε short_classifier = true /\
  matches short_classifier (type (closed_example k)) (𝓤 1) /\ supported short_classifier 0.
Proof. repeat split; reflexivity. Qed.

End CertificateBudgetObstruction.
Print Assumptions CertificateBudgetObstruction.support_floor.
Print Assumptions CertificateBudgetObstruction.source_supported.
Print Assumptions CertificateBudgetObstruction.classifier_budget_grows.
Print Assumptions CertificateBudgetObstruction.no_uniform_classifier_budget.
Print Assumptions CertificateBudgetObstruction.source_rank_zero.
Print Assumptions CertificateBudgetObstruction.short_classifier_checked.
