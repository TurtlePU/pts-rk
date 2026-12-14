(** Retained spans for the literal original packet constructors and views.
    Conversion peeling keeps the spent budget separate from its premises. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateRenaming CertificateSubstitution CertificateEqualityOperations
  CertificatePackets CertificateInversion CertificateSpanBudget CertificateParallelSpans
  CertificateClassifierBounds CertificateMass.

Module CertificateSpanPackets.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution
  CertificateEqualityOperations.CertificateEqualityOperations CertificatePackets.CertificatePackets
  CertificateInversion.CertificateInversion CertificateSpanBudget.CertificateSpanBudget
  CertificateParallelSpans.CertificateParallelSpans
  CertificateClassifierBounds.CertificateClassifierBounds CertificateMass.CertificateMass.

Definition budget {n G t A} (p : @CertificateFor n G t A) R := supported (raw p) R.

Lemma peel_height n (p : Certificate n) : height (fst (peel p)) <= height p.
Proof.
  induction p; cbn [peel fst height] in *; try lia.
  destruct (peel p1) as [q link']; cbn [fst] in IHp1 |- *; lia.
Qed.

Lemma budget_mono n G t A (p : @CertificateFor n G t A) R S :
  budget p R -> R <= S -> budget p S.
Proof. apply supported_mono. Qed.

Lemma sort_budget n (G : Ctx nat n) a : budget (sort_certificate G a) 0.
Proof. exact I. Qed.
Lemma variable_budget n (G : Ctx nat n) i : budget (variable_certificate G i) 0.
Proof. exact I. Qed.
Lemma product_budget n G A B a b (P : @CertificateFor n G A (𝓤 a))
  (Q : CertificateFor (G & A) B (𝓤 b)) R S :
  budget P R -> budget Q S -> budget (product_certificate P Q) (Nat.max R S).
Proof. intros HP HQ; split; eapply supported_mono; eauto; lia. Qed.
Lemma lambda_budget n G A t B a (P : @CertificateFor n G A (𝓤 a))
  (Q : CertificateFor (G & A) t B) R S :
  budget P R -> budget Q S -> budget (lambda_certificate P Q) (Nat.max R S).
Proof. intros HP HQ; split; eapply supported_mono; eauto; lia. Qed.
Lemma application_budget n G f u A B (P : @CertificateFor n G f (Π A B))
  (Q : CertificateFor G u A) R S :
  budget P R -> budget Q S -> budget (application_certificate P Q) (Nat.max R S).
Proof. intros HP HQ; split; eapply supported_mono; eauto; lia. Qed.

Lemma product_parts_budget n G A B T (P : @CertificateFor n G (Π A B) T) R :
  budget P R -> budget (snd (projT2 (projT2 (product_parts P)))) R.
Proof.
  intro HP; pose proof (parts_supported _ (raw P) R HP) as HB.
  rewrite (CertificateClassifierErasure.CertificateClassifierErasure.extract_parts
    _ (raw P) _ _ _ (proj1 (raw_checked P)) (proj1 (proj2 (raw_checked P)))) in HB.
  exact HB.
Qed.

Lemma conversion_budget n G t A B a (p : @CertificateFor n G t A)
  (q : CertificateFor G B (𝓤 a)) e HE R Q k :
  budget p R -> budget q Q -> span k A B ->
  budget (conversion_certificate p q e HE) (Nat.max (R+k) Q).
Proof.
  intros HP HQ HS; unfold budget in *; cbn [conversion_certificate raw supported].
  exists k; split; [lia | split].
  - eapply supported_mono; [exact HP | lia].
  - split; [eapply supported_mono; [exact HQ | lia] | exact HS].
Qed.

Lemma substitution_budget n G A t T u (p : @CertificateFor (S n) (G & A) t T)
  (q : CertificateFor G u A) R Q :
  budget p R -> budget q Q -> budget (substitution_certificate p q) (R+Q).
Proof.
  intros HP HQ; unfold budget in *; cbn [substitution_certificate raw].
  apply replaced_supported; [exact HP |].
  intro i; dependent elimination i as [fzero | fsucc j];
    cbn [fin_match variable_certificate raw supported]; auto.
Qed.

Lemma weaken_budget n G t T (p : @CertificateFor n G t T) A R :
  budget p R -> budget (weaken_packet p A) R.
Proof. apply renamed_supported. Qed.

Lemma binder_budget n G A A' a t T (pA : @CertificateFor n G A (𝓤 a))
  e (HE : witnessed e A A') (p : CertificateFor (G & A) t T) R Q k :
  budget p R -> budget pA Q -> span k A A' ->
  budget (binder_certificate pA e HE p) (R + Nat.max k Q).
Proof.
  intros HP HQ HS; unfold budget in *; cbn [binder_certificate raw].
  apply replaced_supported; [exact HP |].
  intro i; dependent elimination i as [fzero | fsucc j].
  - cbn [fin_match conversion_certificate variable_certificate weaken_packet raw supported].
    exists k; split; [lia | split; [exact I | split]].
    + eapply supported_mono; [apply renamed_supported; exact HQ | lia].
    + change (span k (shift A') (shift A)); unfold shift.
      apply span_rename, span_symmetric; exact HS.
  - exact I.
Qed.

Theorem product_view n G A B T (P : @CertificateFor n G (Π A B) T) R :
  budget P R -> exists a b (PA : CertificateFor G A (𝓤 a))
    (PB : CertificateFor (G & A) B (𝓤 b)) k,
    k <= R /\ budget PA (R-k) /\ budget PB (R-k) /\
    span k (𝓤 (Nat.max (S a) b)) T /\
    height (raw PA) < height (raw P) /\ height (raw PB) < height (raw P) /\
    certificate_mass (raw PA) + certificate_mass (raw PB) <= certificate_mass (raw P).
Proof.
  intro HR; destruct (raw_checked P) as [HC [HS HT]].
  pose proof (peel_correct _ (raw P) G HC) as HP.
  pose proof (peel_height _ (raw P)) as HDP; pose proof (peel_mass _ (raw P)) as HMP.
  destruct (peel_supported _ (raw P) G R HC HR) as [k [HK [HB HE]]].
  destruct (peel (raw P)) as [q e]; cbn [fst snd] in HP,HB,HE,HDP,HMP.
  destruct HP as [HQ [HD [ES _]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EA EB; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HA HB'] MA] MB]; apply matchesb_correct in MA,MB.
  exists n0,n1, {| raw := q1; raw_checked := conj HA MA |},
    {| raw := q2; raw_checked := conj HB' MB |}, k.
  cbn [supported] in HB; destruct HB as [HBA HBB]; repeat split; try assumption;
    cbn [raw]; cbn [height certificate_mass] in HDP,HMP; lia.
Qed.

Theorem lambda_view n G A t T (P : @CertificateFor n G (lam A t) T) R :
  budget P R -> exists a B (PA : CertificateFor G A (𝓤 a))
    (PB : CertificateFor (G & A) t B) k,
    k <= R /\ budget PA (R-k) /\ budget PB (R-k) /\ span k (Π A B) T /\
    height (raw PA) < height (raw P) /\ height (raw PB) < height (raw P) /\
    certificate_mass (raw PA) + certificate_mass (raw PB) <= certificate_mass (raw P).
Proof.
  intro HR; destruct (raw_checked P) as [HC [HS HT]].
  pose proof (peel_correct _ (raw P) G HC) as HP.
  pose proof (peel_height _ (raw P)) as HDP; pose proof (peel_mass _ (raw P)) as HMP.
  destruct (peel_supported _ (raw P) G R HC HR) as [k [HK [HB HE]]].
  destruct (peel (raw P)) as [q e]; cbn [fst snd] in HP,HB,HE,HDP,HMP.
  destruct HP as [HQ [HD [ES _]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EA Et; subst t0 t1.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HA HB'] MA] MB]; apply matchesb_correct in MA,MB.
  exists n0,t2, {| raw := q1; raw_checked := conj HA MA |},
    {| raw := q2; raw_checked := conj HB' MB |}, k.
  cbn [supported] in HB; destruct HB as [HBA HBB]; repeat split; try assumption;
    cbn [raw]; cbn [height certificate_mass] in HDP,HMP; lia.
Qed.

Theorem application_view n G f u T (P : @CertificateFor n G (app f u) T) R :
  budget P R -> exists A B (PF : CertificateFor G f (Π A B))
    (PU : CertificateFor G u A) k,
    k <= R /\ budget PF (R-k) /\ budget PU (R-k) /\ span k (B ◁ u) T /\
    height (raw PF) < height (raw P) /\ height (raw PU) < height (raw P) /\
    certificate_mass (raw PF) + certificate_mass (raw PU) <= certificate_mass (raw P).
Proof.
  intro HR; destruct (raw_checked P) as [HC [HS HT]].
  pose proof (peel_correct _ (raw P) G HC) as HP.
  pose proof (peel_height _ (raw P)) as HDP; pose proof (peel_mass _ (raw P)) as HMP.
  destruct (peel_supported _ (raw P) G R HC HR) as [k [HK [HB HE]]].
  destruct (peel (raw P)) as [q e]; cbn [fst snd] in HP,HB,HE,HDP,HMP.
  destruct HP as [HQ [HD [ES _]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as Ef Eu; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HF HU] MF] MU]; apply matchesb_correct in MF,MU.
  exists t1,t2, {| raw := q1; raw_checked := conj HF MF |},
    {| raw := q2; raw_checked := conj HU MU |}, k.
  cbn [supported] in HB; destruct HB as [HF' HU']; repeat split; try assumption;
    cbn [raw]; cbn [height certificate_mass] in HDP,HMP; lia.
Qed.

End CertificateSpanPackets.
Print Assumptions CertificateSpanPackets.conversion_budget.
Print Assumptions CertificateSpanPackets.substitution_budget.
Print Assumptions CertificateSpanPackets.binder_budget.
Print Assumptions CertificateSpanPackets.product_view.
Print Assumptions CertificateSpanPackets.lambda_view.
Print Assumptions CertificateSpanPackets.application_view.
