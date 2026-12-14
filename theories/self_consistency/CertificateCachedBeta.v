(** Cached dependent beta transport, with all bounds on the same actual
    returned original certificate. Classifier payloads remain explicit. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets CertificateSubstitution
  CertificateEqualityOperations CertificateMass CertificatePacketMass CertificateClassifierErasure
  CertificateClassifierBounds CertificateSpanBudget CertificateParallelSpans CertificateSpanPackets
  CertificateBetaTransport CertificateBetaMass CertificateHereditaryCache CertificateCacheViews
  CertificateCacheCorrectness.

Module CertificateCachedBeta.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateSubstitution.CertificateSubstitution CertificateEqualityOperations.CertificateEqualityOperations
  CertificateMass.CertificateMass CertificatePacketMass.CertificatePacketMass
  CertificateClassifierErasure.CertificateClassifierErasure CertificateClassifierBounds.CertificateClassifierBounds
  CertificateSpanBudget.CertificateSpanBudget CertificateParallelSpans.CertificateParallelSpans
  CertificateSpanPackets.CertificateSpanPackets CertificateBetaTransport.CertificateBetaTransport
  CertificateBetaMass.CertificateBetaMass CertificateHereditaryCache.CertificateHereditaryCache
  CertificateCacheViews.CertificateCacheViews CertificateCacheCorrectness.CertificateCacheCorrectness.

Lemma beta_packet_cached n G Ann body C u A T a r
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
  (PU : CertificateFor G u A) (PC : CertificateFor G T (𝓤 r)) d HD e HE :
  cached (raw PB) -> core (raw PU) ->
  cached (raw (beta_packet PA PB PU PC d HD e HE)).
Proof.
  intros HB HU; change (core (raw (substitution_certificate PB
    (conversion_certificate PU PA d HD)))).
  apply cached_core,substituted_cached; [exact HB | exact HU].
Qed.

Theorem beta_preserves_cached n G Ann body u T r
  (P : @CertificateFor n G (app (lam Ann body) u) T)
  (PC : CertificateFor G T (𝓤 r)) R Q M :
  core (raw P) -> budget P R -> budget PC Q ->
  certificate_mass (raw P) <= M -> certificate_mass (raw PC) <= M ->
  context_mass G <= M ->
  exists P' : CertificateFor G (body ◁ u) T,
    cached (raw P') /\
    budget P' (Nat.max (3*R) Q) /\
    height (raw P') <= 2*height (raw P)+height (raw PC)+3 /\
    certificate_mass (raw P') <= beta_mass_bound R M /\
    forall H, execute (raw P') G H = (r,raw PC).
Proof.
  intros HPcache HR HQ MP MC MG.
  pose proof (certificate_mass_positive _ (raw P)) as Hpos.
  assert (HM : 1 <= M) by lia.
  destruct (application_cached_view _ _ _ _ _ P R HPcache HR)
    as [A [B [PF [PU [j [HJ [HF [HU [HBT [HHF [HHU [HMP [CF CU]]]]]]]]]]]]].
  destruct (lambda_cached_view _ _ _ _ _ PF (R-j) (cached_core _ _ CF) HF)
    as [a [C [PA [PB [k [HK [HA [HB [HE [HHA [HHB [HMF [CA CB]]]]]]]]]]]]].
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
  { apply beta_packet_cached; [exact CB | apply cached_core,CU]. }
  split.
  - eapply budget_mono; [apply beta_budget; eassumption | lia].
  - split.
    + eapply Nat.le_trans; [apply beta_height |]; lia.
    + split.
      * unfold beta_mass_bound; apply beta_mass; assumption.
      * intro H; apply beta_classifier.
Qed.

Theorem beta_cached n G Ann body u T (P : @CertificateFor n G (app (lam Ann body) u) T)
  H R M : valid_environment G H -> cached (raw P) -> budget P R ->
  certificate_mass (raw P) <= M -> context_mass G <= M ->
  exists P' : CertificateFor G (body ◁ u) T,
    cached (raw P') /\ budget P' (3*R) /\
    height (raw P') <= 3*height (raw P)+3 /\
    certificate_mass (raw P') <= beta_mass_bound R M.
Proof.
  intros HH HP HR HM HG.
  destruct (available_classifier _ _ _ _ P H R HH HP HR)
    as [r [PC [HC [HD [MC EC]]]]].
  destruct (beta_preserves_cached _ _ _ _ _ _ _ P PC R R M
    (cached_core _ _ HP) HR HC HM ltac:(lia) HG)
    as [P' [HCache [HS [HDepth [HMass HE]]]]].
  exists P'; split; [exact HCache | split].
  - eapply budget_mono; [exact HS | lia].
  - split; [lia | exact HMass].
Qed.

End CertificateCachedBeta.
Print Assumptions CertificateCachedBeta.beta_preserves_cached.
Print Assumptions CertificateCachedBeta.beta_cached.
