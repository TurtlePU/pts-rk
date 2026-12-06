(** The dependent beta transport with bounded, actual equality witnesses.
    Span height and expanded witness mass are kept separate. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateEqualityOperations CertificateMass CertificatePacketMass
  CertificateClassifierErasure CertificateClassifierBounds CertificateSpanBudget
  CertificateParallelSpans CertificateParallelErasureBounds CertificateSpanPackets
  CertificateBetaTransport.

Module CertificateBetaMass.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateEqualityOperations.CertificateEqualityOperations CertificateMass.CertificateMass
  CertificatePacketMass.CertificatePacketMass
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateSpanBudget.CertificateSpanBudget
  CertificateParallelSpans.CertificateParallelSpans
  CertificateParallelErasureBounds.CertificateParallelErasureBounds
  CertificateSpanPackets.CertificateSpanPackets CertificateBetaTransport.CertificateBetaTransport.

Lemma type_mass n (p : Certificate n) : nodes (type p) <= certificate_mass p ^ 2.
Proof.
  destruct p; cbn [type nodes certificate_mass]; try (cbn [Nat.pow]; nia).
  eapply Nat.le_trans; [apply nodes_subst |]; cbn [Nat.pow]; nia.
Qed.

Lemma typed_fields n G t A (p : @CertificateFor n G t A) M :
  certificate_mass (raw p) <= M -> nodes t <= M /\ nodes A <= M^2.
Proof.
  intro HM; split.
  - eapply Nat.le_trans; [apply typed_subject_mass | exact HM].
  - pose proof (type_mass _ (raw p)) as H.
    rewrite (proj2 (proj2 (raw_checked p))) in H.
    eapply Nat.le_trans; [exact H | apply Nat.pow_le_mono_l; exact HM].
Qed.

Definition span_mass_bound R N := 2+2*(R+1)*(bound (tower R N)+1).

Lemma bounded_span n k (t u : Term nat n) R N :
  span k t u -> k <= R -> nodes t <= N -> nodes u <= N ->
  exists e, witnessed e t u /\ equality_mass e <= span_mass_bound R N.
Proof.
  intros HS HK HT HU.
  destruct (span_bounded_witness _ _ _ _ HS) as [e [HE HM]].
  assert (HBT : bound (tower k (nodes t)) <= bound (tower R N)).
  { apply bound_monotone; eapply Nat.le_trans; [apply tower_monotone; exact HT |].
    apply tower_height_monotone; exact HK. }
  assert (HBU : bound (tower k (nodes u)) <= bound (tower R N)).
  { apply bound_monotone; eapply Nat.le_trans; [apply tower_monotone; exact HU |].
    apply tower_height_monotone; exact HK. }
  exists e; split; [exact HE |].
  unfold span_mass_bound.
  assert (XT : (k+1)*(bound (tower k (nodes t))+1) <=
    (R+1)*(bound (tower R N)+1)) by (apply Nat.mul_le_mono; lia).
  assert (XU : (k+1)*(bound (tower k (nodes u))+1) <=
    (R+1)*(bound (tower R N)+1)) by (apply Nat.mul_le_mono; lia).
  lia.
Qed.

Definition beta_mass_bound R M :=
  (M+1)*span_mass_bound R (M^3) + 20*(M+1)^3.

Lemma beta_mass n G Ann body C u A T a r
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
  (PU : CertificateFor G u A) (PC : CertificateFor G T (𝓤 r)) d HD e HE M E :
  1 <= M -> context_mass G <= M ->
  certificate_mass (raw PA) <= M -> certificate_mass (raw PB) <= M ->
  certificate_mass (raw PU) <= M -> certificate_mass (raw PC) <= M ->
  equality_mass d <= E -> equality_mass e <= E ->
  certificate_mass (raw (beta_packet PA PB PU PC d HD e HE)) <=
    (M+1)*E+20*(M+1)^3.
Proof.
  intros HM HG HA HB HU HC HD' HE'.
  destruct (typed_fields _ _ _ _ PA M HA) as [HAnn _].
  destruct (typed_fields _ _ _ _ PB M HB) as [Hbody HCty].
  destruct (typed_fields _ _ _ _ PU M HU) as [Hu HAty].
  destruct (typed_fields _ _ _ _ PC M HC) as [HT _].
  assert (Hbs : nodes (body ◁ u) <= M^2).
  { eapply Nat.le_trans; [apply nodes_subst |].
    rewrite Nat.pow_2_r; apply Nat.mul_le_mono; assumption. }
  assert (HCs : nodes (C ◁ u) <= M^3).
  { eapply Nat.le_trans; [apply nodes_subst |].
    eapply Nat.le_trans; [apply Nat.mul_le_mono; [exact HCty | exact Hu] |].
    cbn [Nat.pow]; nia. }
  pose (PU' := conversion_certificate PU PA d HD).
  assert (HU' : certificate_mass (raw PU') <= E+6*M^2).
  { unfold PU'; cbn [conversion_certificate raw certificate_mass].
    cbn [Nat.pow] in *; nia. }
  pose proof (substitution_packet_mass _ _ _ _ _ _ PB PU') as HS.
  assert (HS' : certificate_mass (raw (substitution_certificate PB PU')) <=
    M*(E+6*M^2+M+3+(M+1)*M)).
  { eapply Nat.le_trans; [exact HS |]; apply Nat.mul_le_mono; [exact HB |].
    apply Nat.add_le_mono; [lia | apply Nat.mul_le_mono; lia]. }
  change (1+nodes (body ◁ u)+nodes (C ◁ u)+nodes T+
    certificate_mass (raw (substitution_certificate PB PU'))+
    certificate_mass (raw PC)+equality_mass e <= (M+1)*E+20*(M+1)^3).
  eapply Nat.le_trans with (m := 1+M^2+M^3+M+
    M*(E+6*M^2+M+3+(M+1)*M)+M+E); [lia |].
  cbn [Nat.pow]; nia.
Qed.

Theorem beta_preserves_bounded n G Ann body u T r
  (P : @CertificateFor n G (app (lam Ann body) u) T)
  (PC : CertificateFor G T (𝓤 r)) R Q M :
  budget P R -> budget PC Q ->
  certificate_mass (raw P) <= M -> certificate_mass (raw PC) <= M ->
  context_mass G <= M ->
  exists P' : CertificateFor G (body ◁ u) T,
    budget P' (Nat.max (3*R) Q) /\
    height (raw P') <= 2*height (raw P)+height (raw PC)+3 /\
    certificate_mass (raw P') <= beta_mass_bound R M /\
    forall H, execute (raw P') G H = (r,raw PC).
Proof.
  intros HR HQ MP MC MG.
  pose proof (certificate_mass_positive _ (raw P)) as Hpos.
  assert (HM : 1 <= M) by lia.
  destruct (application_view _ _ _ _ _ P R HR)
    as [A [B [PF [PU [j [HJ [HF [HU [HBT [HHF [HHU HMP]]]]]]]]]]].
  destruct (lambda_view _ _ _ _ _ PF (R-j) HF)
    as [a [C [PA [PB [k [HK [HA [HB [HE [HHA [HHB HMF]]]]]]]]]]].
  assert (MA : certificate_mass (raw PA) <= M) by lia.
  assert (MB : certificate_mass (raw PB) <= M) by lia.
  assert (MU : certificate_mass (raw PU) <= M) by lia.
  destruct (typed_fields _ _ _ _ PA M MA) as [HAnn _].
  destruct (typed_fields _ _ _ _ PB M MB) as [Hbody HC].
  destruct (typed_fields _ _ _ _ PU M MU) as [Hu HAty].
  destruct (typed_fields _ _ _ _ PC M MC) as [HT _].
  assert (H23 : M^2 <= M^3) by (apply Nat.pow_le_mono_r; lia).
  assert (H13 : M <= M^3) by (cbn [Nat.pow]; nia).
  assert (HCs : nodes (C ◁ u) <= M^3).
  { eapply Nat.le_trans; [apply nodes_subst |].
    eapply Nat.le_trans; [apply Nat.mul_le_mono; [exact HC | exact Hu] |].
    cbn [Nat.pow]; nia. }
  destruct (product_projection _ _ _ _ _ _ HE) as [HAnn' HCod].
  pose proof (span_symmetric _ _ _ _ HAnn') as HAnnBack.
  destruct (bounded_span _ _ _ _ R (M^3)
    HAnnBack ltac:(lia) ltac:(lia) ltac:(lia)) as [d [HD MD]].
  assert (HOut : span (k+j) (C ◁ u) T).
  { eapply span_transitive; [apply span_replace; exact HCod | exact HBT]. }
  destruct (bounded_span _ _ _ _ R (M^3) HOut ltac:(lia) HCs ltac:(lia)) as [e [HE' ME]].
  exists (beta_packet PA PB PU PC d HD e HE'); split.
  - eapply budget_mono; [apply beta_budget; eassumption | lia].
  - split.
    + eapply Nat.le_trans; [apply beta_height |]; lia.
    + split.
      * unfold beta_mass_bound; apply beta_mass; assumption.
      * intro H; apply beta_classifier.
Qed.

End CertificateBetaMass.
Print Assumptions CertificateBetaMass.bounded_span.
Print Assumptions CertificateBetaMass.beta_preserves_bounded.
