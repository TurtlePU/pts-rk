(** Parallel-height annotations on the ORIGINAL raw certificate tree.
    This predicate neither changes [check] nor supplies typing on its own.
    A conversion spends its retained span height along the term-proof branch;
    the classifier branch is bounded independently. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Confluence.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateRenaming CertificateSubstitution CertificateEqualityOperations
  CertificateConversionBounds CertificateParallelSpans CertificateInversion.

Module CertificateSpanBudget.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelSpans.CertificateParallelSpans
  CertificateInversion.CertificateInversion.

Lemma path_replace n k (t u : Term nat n) : path k t u ->
  forall m (s : Fin n -> Term nat m), path k (replace s t) (replace s u).
Proof.
  intro H; induction H; intros m s; [constructor |].
  econstructor; [apply Confluence.par_step_replace; [intro; constructor | exact H] | apply IHpath].
Qed.
Lemma span_replace n k (t u : Term nat n) m (s : Fin n -> Term nat m) :
  span k t u -> span k (replace s t) (replace s u).
Proof.
  intros [v [HT HU]]; exists (replace s v); split; apply path_replace; assumption.
Qed.
Lemma path_rename n k (t u : Term nat n) : path k t u ->
  forall m (f : Fin n -> Fin m), path k (rename f t) (rename f u).
Proof.
  intro H; induction H; intros m f; [constructor |].
  econstructor; [|apply IHpath].
  clear IHpath H0; revert m f; induction H; intros;
    cbn [rename]; try rewrite rename_subst; constructor; auto.
Qed.
Lemma span_rename n k (t u : Term nat n) m (f : Fin n -> Fin m) :
  span k t u -> span k (rename f t) (rename f u).
Proof.
  intros [v [HT HU]]; exists (rename f v); split; apply path_rename; assumption.
Qed.

Fixpoint supported {n} (p : Certificate n) R : Prop :=
  match p with
  | SortRule _ | VariableRule _ _ => True
  | ProductRule _ _ _ _ p q | AbstractionRule _ _ _ _ p q |
      ApplicationRule _ _ _ _ p q => supported p R /\ supported q R
  | ConversionRule _ A B _ p q _ => exists k,
      k <= R /\ supported p (R-k) /\ supported q R /\ span k A B
  end.

Lemma supported_mono n (p : Certificate n) : forall R S,
  supported p R -> R <= S -> supported p S.
Proof.
  induction p; intros R S HP HR; cbn [supported] in *; try exact I;
    try (destruct HP; split; eauto; fail).
  destruct HP as [k [HK [HP [HQ HE]]]]; exists k; split; [lia |].
  split; [eapply IHp1; [exact HP | lia] | split; [eapply IHp2; eassumption | exact HE]].
Qed.

Fixpoint raw_budget {n} (p : Certificate n) : nat :=
  match p with
  | SortRule _ | VariableRule _ _ => 0
  | ProductRule _ _ _ _ p q | AbstractionRule _ _ _ _ p q |
      ApplicationRule _ _ _ _ p q => Nat.max (raw_budget p) (raw_budget q)
  | ConversionRule _ _ _ _ p q e => Nat.max (raw_budget p + rounds e) (raw_budget q)
  end.

Theorem checked_supported n (p : Certificate n) : forall G,
  check G p = true -> supported p (raw_budget p).
Proof.
  induction p; intros G HP; cbn [check] in HP;
    repeat rewrite andb_true_iff in HP; cbn [supported raw_budget]; try exact I.
  - destruct HP as [[[HP HQ] EP] EQ]; split.
    + eapply supported_mono; [exact (IHp1 G HP) | lia].
    + eapply supported_mono; [exact (IHp2 (G & t) HQ) | lia].
  - destruct HP as [[[HP HQ] EP] EQ]; split.
    + eapply supported_mono; [exact (IHp1 G HP) | lia].
    + eapply supported_mono; [exact (IHp2 (G & t) HQ) | lia].
  - destruct HP as [[[HP HQ] EP] EQ]; split.
    + eapply supported_mono; [exact (IHp1 G HP) | lia].
    + eapply supported_mono; [exact (IHp2 G HQ) | lia].
  -
  destruct HP as [[[[[[HP HQ] EP] EQ] HE] ES] ET].
  apply term_eqb_correct in ES,ET.
  exists (rounds e); split; [lia |]; split.
  + eapply supported_mono; [exact (IHp1 G HP) | lia].
  + split; [eapply supported_mono; [exact (IHp2 G HQ) | lia] |].
    apply (witnessed_span _ e); repeat split; assumption.
Qed.

Theorem renamed_supported n (p : Certificate n) : forall R m f,
  supported p R -> supported (@rename_certificate n p m f) R.
Proof.
  induction p; intros R m rho HP; cbn [supported rename_certificate] in *; try exact I;
    try (destruct HP; split; auto; fail).
  destruct HP as [k [HK [HP [HQ HE]]]]; exists k; repeat split; auto.
  apply span_rename; exact HE.
Qed.

Lemma lifted_supported n m s (qs : Fin n -> Certificate m) A Q :
  (forall i, supported (qs i) Q) ->
  forall i, supported (lift_certificates s qs A i) Q.
Proof.
  intros H i; dependent elimination i as [fzero | fsucc j].
  - exact I.
  - apply renamed_supported,H.
Qed.

Theorem replaced_supported n (p : Certificate n) : forall R m s qs Q,
  supported p R -> (forall i, supported (qs i) Q) ->
  supported (@replace_certificate n p m s qs) (R+Q).
Proof.
  induction p; intros R m s qs Q HP HQ; cbn [supported replace_certificate] in *.
  - exact I.
  - eapply supported_mono; [apply HQ | lia].
  - destruct HP; split; [eapply IHp1 | eapply IHp2]; eauto using lifted_supported.
  - destruct HP; split; [eapply IHp1 | eapply IHp2]; eauto using lifted_supported.
  - destruct HP; split; [eapply IHp1 | eapply IHp2]; eauto.
  - destruct HP as [k [HK [HP [HPQ HE]]]]; exists k; split; [lia |]; split.
    + replace (R+Q-k) with (R-k+Q) by lia; eapply IHp1; eassumption.
    + split; [eapply IHp2; eassumption | apply span_replace; exact HE].
Qed.

Theorem peel_supported n (p : Certificate n) : forall G R,
  check G p = true -> supported p R ->
  exists k, k <= R /\ supported (fst (peel p)) (R-k) /\
    span k (type (fst (peel p))) (type p).
Proof.
  induction p; intros G R HC HP;
    try (exists 0; cbn [peel fst]; rewrite Nat.sub_0_r;
      split; [lia | split; [exact HP | apply span_reflexive]]; fail).
  cbn [check] in HC; repeat rewrite andb_true_iff in HC.
  destruct HC as [[[[[[HC HQ] EP] EQ] HE] ES] ET].
  apply matchesb_correct in EP; destruct EP as [SP TP].
  cbn [supported] in HP; destruct HP as [l [HL [HP [HPQ HEL]]]].
  destruct (IHp1 G (R-l) HC HP) as [k [HK [HB HES]]].
  destruct (peel p1) as [b e'] eqn:EP'; cbn [fst] in HB,HES.
  rewrite TP in HES; exists (k+l); split; [lia |].
  cbn [peel]; rewrite EP'; cbn [fst type]; split.
  - replace (R-(k+l)) with (R-l-k) by lia; exact HB.
  - eapply span_transitive; eassumption.
Qed.

End CertificateSpanBudget.
Print Assumptions CertificateSpanBudget.checked_supported.
Print Assumptions CertificateSpanBudget.replaced_supported.
Print Assumptions CertificateSpanBudget.peel_supported.
