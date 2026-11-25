(** One annotated parallel instruction preserves the main cache, with support,
    depth and mass bounds on the same actual ORIGINAL checked packet. The
    source term's nodes pay for context extensions inside this instruction. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateSubstitution
  CertificateEqualityOperations CertificatePackets CertificateClassifierErasure
  CertificateClassifierBounds CertificateMass CertificatePacketMass CertificateSpanBudget
  CertificateConversionBounds CertificateParallelTraces CertificateParallelSpans
  CertificateSpanPackets CertificateBetaTransport CertificateBetaMass
  CertificateHereditaryCache CertificateCacheCorrectness CertificateCacheViews
  CertificateCachedBeta CertificateParallelResource CertificateParallelPackets.

Module CertificateCachedParallel.
Import NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution
  CertificateEqualityOperations.CertificateEqualityOperations CertificatePackets.CertificatePackets
  CertificateClassifierErasure.CertificateClassifierErasure CertificateClassifierBounds.CertificateClassifierBounds
  CertificateMass.CertificateMass CertificatePacketMass.CertificatePacketMass
  CertificateSpanBudget.CertificateSpanBudget CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelTraces.CertificateParallelTraces CertificateParallelSpans.CertificateParallelSpans
  CertificateSpanPackets.CertificateSpanPackets CertificateBetaTransport.CertificateBetaTransport
  CertificateBetaMass.CertificateBetaMass CertificateHereditaryCache.CertificateHereditaryCache
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateCacheViews.CertificateCacheViews
  CertificateCachedBeta.CertificateCachedBeta CertificateParallelResource.CertificateParallelResource
  CertificateParallelPackets.CertificateParallelPackets.

Theorem instruction_cached n (s : instruction n) :
  forall G T (P : CertificateFor G (source s) T) H R M D,
  valid_environment G H -> cached (raw P) -> budget P R ->
  certificate_mass (raw P)+context_mass G+nodes (source s) <= M ->
  height (raw P) <= D ->
  exists P' : CertificateFor G (target s) T,
    cached (raw P') /\ budget P' (4*weight s*(R+1)) /\
    height (raw P') <= 4*weight s*(D+2) /\
    certificate_mass (raw P') <= mass_envelope (weight s) (coefficient R M).
Proof.
  induction s as [n t|n a IHa b IHb|n a IHa b IHb|
    n f IHf u IHu|n Ann b IHb u IHu];
    intros G T P H R M D HH HP HR HM HD;
    cbn [source target] in *.
  all: pose proof (coefficient_bound R M) as Hcoef.
  all: destruct (field_bounds M) as [BF0 [BF1 [BF2 [BF3 BF4]]]].
  all: pose proof (field_pair_bound M) as BF5.
  - exists P; split; [exact HP | split].
    + eapply budget_mono; [exact HR | cbn [weight]; nia].
    + split; [cbn [weight]; nia |].
      eapply Nat.le_trans; [|apply envelope_inflation]; lia.
  - destruct (available_classifier _ _ _ _ P H R HH HP HR)
      as [r [PC [HPC [DPC [MPC EC]]]]].
    destruct (product_cached_view _ _ _ _ _ P R (cached_core _ _ HP) HR)
      as [i [j [PA [PB [k [HK [HA [HB [HE [DA [DB [MAB [CA CB]]]]]]]]]]]]].
    cbn [nodes] in HM.
    destruct (IHa G _ PA H R M D HH CA
      (budget_mono _ _ _ _ PA _ R HA ltac:(lia)) ltac:(lia) ltac:(lia))
      as [PA' [CA' [HA' [DA' MA']]]].
    destruct (IHb _ _ PB (extend H i (raw PA)) R M D
      (extended_valid _ _ _ _ _ _ HH (raw_checked PA)) CB
      (budget_mono _ _ _ _ PB _ R HB ltac:(lia)) ltac:(cbn [context_mass]; lia) ltac:(lia))
      as [PB' [CB' [HB' [DB' MB']]]].
    pose proof (typed_subject_mass _ _ _ _ PA) as NA.
    pose proof (typed_subject_mass _ _ _ _ PC) as NT.
    pose proof (instruction_fields _ a M ltac:(lia)) as NA'.
    pose proof (instruction_fields _ b M ltac:(lia)) as NB'.
    pose proof (instruction_fields _ (Product a b) M ltac:(cbn [source nodes]; lia)) as NP'.
    cbn [target] in NP'.
    destruct (bounded_span _ _ _ _ (R+1) (field_bound M)
      (instruction_span _ a) ltac:(lia) ltac:(lia) ltac:(lia)) as [d [Hd Md]].
    destruct (bounded_span _ _ _ _ (R+1) (field_bound M)
      HE ltac:(lia) ltac:(cbn [nodes]; lia) ltac:(lia)) as [e [He Me]].
    change (equality_mass d <= equality_bound R M) in Md.
    change (equality_mass e <= equality_bound R M) in Me.
    pose (PB'' := binder_certificate PA d Hd PB').
    pose (Q := conversion_certificate (product_certificate PA' PB'') PC e He).
    assert (CB'' : cached (raw PB'')) by (apply binder_cached,CB').
    assert (HB'' : budget PB'' (4*weight b*(R+1)+Nat.max 1 R)).
    { apply binder_budget; [exact HB' | eapply budget_mono; [exact HA | lia] | apply instruction_span]. }
    pose proof (binder_height _ _ _ _ _ _ _ PA d Hd PB') as DB''.
    assert (MB'' : certificate_mass (raw PB'') <=
      certificate_mass (raw PB')*(certificate_mass (raw PB')+coefficient R M)).
    { apply binder_mass with (B:=field_bound M) (E:=equality_bound R M); lia. }
    exists Q; split.
    { change (cached (raw PA') /\ cached (raw PB'')); auto. }
    split.
    + unfold Q; eapply budget_mono.
      * apply conversion_budget; [apply product_budget; eassumption | exact HPC | exact HE].
      * cbn [weight]; nia.
    + split.
      * unfold Q; cbn [conversion_certificate product_certificate raw height].
        fold PB'' in DB''; cbn [weight]; nia.
      * assert (MQ : certificate_mass (raw Q) <=
          certificate_mass (raw PB')*(certificate_mass (raw PB')+coefficient R M)+
          certificate_mass (raw PA')+coefficient R M).
        { pose proof (conversion_mass _ _ _ _ _ _ (product_certificate PA' PB'') PC e He
            (field_bound M) (equality_bound R M) ltac:(lia)
            ltac:(cbn [nodes]; lia) ltac:(lia) ltac:(lia) Me) as HX.
          fold Q in HX; cbn [product_certificate raw certificate_mass] in HX; lia. }
        eapply Nat.le_trans; [exact MQ |].
        eapply Nat.le_trans; [apply binder_envelope; [exact MB' | exact MA'] |].
        apply envelope_mono; cbn [weight]; lia.
  - destruct (available_classifier _ _ _ _ P H R HH HP HR)
      as [r [PC [HPC [DPC [MPC EC]]]]].
    destruct (lambda_cached_view _ _ _ _ _ P R (cached_core _ _ HP) HR)
      as [i [C [PA [PB [k [HK [HA [HB [HE [DA [DB [MAB [CA CB]]]]]]]]]]]]].
    cbn [nodes] in HM.
    destruct (IHa G _ PA H R M D HH CA
      (budget_mono _ _ _ _ PA _ R HA ltac:(lia)) ltac:(lia) ltac:(lia))
      as [PA' [CA' [HA' [DA' MA']]]].
    destruct (IHb _ _ PB (extend H i (raw PA)) R M D
      (extended_valid _ _ _ _ _ _ HH (raw_checked PA)) CB
      (budget_mono _ _ _ _ PB _ R HB ltac:(lia)) ltac:(cbn [context_mass]; lia) ltac:(lia))
      as [PB' [CB' [HB' [DB' MB']]]].
    destruct (typed_fields _ _ _ _ PB M ltac:(lia)) as [NB NC].
    pose proof (typed_subject_mass _ _ _ _ PA) as NA.
    pose proof (typed_subject_mass _ _ _ _ PC) as NT.
    pose proof (instruction_fields _ a M ltac:(lia)) as NA'.
    pose proof (instruction_fields _ b M ltac:(lia)) as NB'.
    pose proof (instruction_fields _ (Lambda a b) M ltac:(cbn [source nodes]; lia)) as NP'.
    cbn [target] in NP'.
    assert (HTy : nodes (Π (target a) C) <= field_bound M) by (cbn [nodes]; lia).
    assert (HOut : span (1+k) (Π (target a) C) T).
    { eapply span_transitive; [|exact HE].
      change (span (Nat.max 1 0) (Π (target a) C) (Π (source a) C)).
      apply product_span; [apply span_symmetric,instruction_span | apply span_reflexive]. }
    destruct (bounded_span _ _ _ _ (R+1) (field_bound M)
      (instruction_span _ a) ltac:(lia) ltac:(lia) ltac:(lia)) as [d [Hd Md]].
    destruct (bounded_span _ _ _ _ (R+1) (field_bound M)
      HOut ltac:(lia) HTy ltac:(lia)) as [e [He Me]].
    change (equality_mass d <= equality_bound R M) in Md.
    change (equality_mass e <= equality_bound R M) in Me.
    pose (PB'' := binder_certificate PA d Hd PB').
    pose (Q := conversion_certificate (lambda_certificate PA' PB'') PC e He).
    assert (CB'' : cached (raw PB'')) by (apply binder_cached,CB').
    assert (HB'' : budget PB'' (4*weight b*(R+1)+Nat.max 1 R)).
    { apply binder_budget; [exact HB' | eapply budget_mono; [exact HA | lia] | apply instruction_span]. }
    pose proof (binder_height _ _ _ _ _ _ _ PA d Hd PB') as DB''.
    assert (MB'' : certificate_mass (raw PB'') <=
      certificate_mass (raw PB')*(certificate_mass (raw PB')+coefficient R M)).
    { apply binder_mass with (B:=field_bound M) (E:=equality_bound R M); lia. }
    exists Q; split.
    { change (cached (raw PA') /\ cached (raw PB'')); auto. }
    split.
    + unfold Q; eapply budget_mono.
      * apply conversion_budget; [apply lambda_budget; eassumption | exact HPC | exact HOut].
      * cbn [weight]; nia.
    + split.
      * unfold Q; cbn [conversion_certificate lambda_certificate raw height].
        fold PB'' in DB''; cbn [weight]; nia.
      * assert (MQ : certificate_mass (raw Q) <=
          certificate_mass (raw PB')*(certificate_mass (raw PB')+coefficient R M)+
          certificate_mass (raw PA')+coefficient R M).
        { pose proof (conversion_mass _ _ _ _ _ _ (lambda_certificate PA' PB'') PC e He
            (field_bound M) (equality_bound R M) ltac:(lia) HTy ltac:(lia) ltac:(lia) Me) as HX.
          fold Q in HX; cbn [lambda_certificate raw certificate_mass] in HX; lia. }
        eapply Nat.le_trans; [exact MQ |].
        eapply Nat.le_trans; [apply binder_envelope; [exact MB' | exact MA'] |].
        apply envelope_mono; cbn [weight]; lia.
  - destruct (available_classifier _ _ _ _ P H R HH HP HR)
      as [r [PC [HPC [DPC [MPC EC]]]]].
    destruct (application_cached_view _ _ _ _ _ P R (cached_core _ _ HP) HR)
      as [A [B [PF [PU [k [HK [HF [HU [HE [DF [DU [MFU [CF CU]]]]]]]]]]]]].
    cbn [nodes] in HM.
    destruct (IHf G _ PF H R M D HH CF
      (budget_mono _ _ _ _ PF _ R HF ltac:(lia)) ltac:(lia) ltac:(lia))
      as [PF' [CF' [HF' [DF' MF']]]].
    destruct (IHu G _ PU H R M D HH CU
      (budget_mono _ _ _ _ PU _ R HU ltac:(lia)) ltac:(lia) ltac:(lia))
      as [PU' [CU' [HU' [DU' MU']]]].
    destruct (typed_fields _ _ _ _ PF M ltac:(lia)) as [NF NAB]; cbn [nodes] in NAB.
    pose proof (typed_subject_mass _ _ _ _ PC) as NT.
    pose proof (instruction_fields _ f M ltac:(lia)) as NF'.
    pose proof (instruction_fields _ u M ltac:(lia)) as NU'.
    pose proof (instruction_fields _ (Application f u) M ltac:(cbn [source nodes]; lia)) as NP'.
    cbn [target] in NP'.
    assert (HTy : nodes (B ◁ target u) <= field_bound M).
    { eapply Nat.le_trans; [apply nodes_subst |].
      eapply Nat.le_trans with (m:=M^2*2^M);
        [apply Nat.mul_le_mono; [lia | exact NU'] | exact BF4]. }
    assert (HOut : span (1+k) (B ◁ target u) T).
    { eapply span_transitive; [apply fixed_body_span,span_symmetric,instruction_span | exact HE]. }
    destruct (bounded_span _ _ _ _ (R+1) (field_bound M)
      HOut ltac:(lia) HTy ltac:(lia)) as [e [He Me]].
    change (equality_mass e <= equality_bound R M) in Me.
    pose (Q := conversion_certificate (application_certificate PF' PU') PC e He).
    exists Q; split.
    { change (cached (raw PF') /\ cached (raw PU')); auto. }
    split.
    + unfold Q; eapply budget_mono.
      * apply conversion_budget; [apply application_budget; eassumption | exact HPC | exact HOut].
      * cbn [weight]; nia.
    + split.
      * unfold Q; cbn [conversion_certificate application_certificate raw height weight]; nia.
      * assert (MQ : certificate_mass (raw Q) <=
          certificate_mass (raw PF')+certificate_mass (raw PU')+coefficient R M).
        { pose proof (conversion_mass _ _ _ _ _ _ (application_certificate PF' PU') PC e He
            (field_bound M) (equality_bound R M) ltac:(lia) HTy ltac:(lia) ltac:(lia) Me) as HX.
          fold Q in HX; cbn [application_certificate raw certificate_mass] in HX; lia. }
        eapply Nat.le_trans; [exact MQ | apply sum_envelope; assumption].
  - destruct (available_classifier _ _ _ _ P H R HH HP HR)
      as [r [PC [HPC [DPC [MPC EC]]]]].
    destruct (application_cached_view _ _ _ _ _ P R (cached_core _ _ HP) HR)
      as [A [B [PF [PU [k [HK [HF [HU [HE [DF [DU [MFU [CF CU]]]]]]]]]]]]].
    destruct (lambda_cached_view _ _ _ _ _ PF (R-k) (cached_core _ _ CF) HF)
      as [i [C [PA [PB [j [HJ [HA [HB [HFC [DA [DB [MAB [CA CB]]]]]]]]]]]]].
    cbn [nodes] in HM.
    destruct (IHb _ _ PB (extend H i (raw PA)) R M D
      (extended_valid _ _ _ _ _ _ HH (raw_checked PA)) CB
      (budget_mono _ _ _ _ PB _ R HB ltac:(lia)) ltac:(cbn [context_mass]; lia) ltac:(lia))
      as [PB' [CB' [HB' [DB' MB']]]].
    destruct (IHu G _ PU H R M D HH CU
      (budget_mono _ _ _ _ PU _ R HU ltac:(lia)) ltac:(lia) ltac:(lia))
      as [PU' [CU' [HU' [DU' MU']]]].
    destruct (typed_fields _ _ _ _ PB M ltac:(lia)) as [NB NC].
    destruct (typed_fields _ _ _ _ PU M ltac:(lia)) as [NU NA].
    pose proof (typed_subject_mass _ _ _ _ PA) as NAnn.
    pose proof (typed_subject_mass _ _ _ _ PC) as NT.
    pose proof (instruction_fields _ u M ltac:(lia)) as NU'.
    pose proof (instruction_fields _ (Beta Ann b u) M ltac:(cbn [source nodes]; lia)) as NP'.
    cbn [target] in NP'.
    assert (HTy : nodes (C ◁ target u) <= field_bound M).
    { eapply Nat.le_trans; [apply nodes_subst |].
      eapply Nat.le_trans; [apply Nat.mul_le_mono; [exact NC | exact NU'] | exact BF4]. }
    destruct (product_projection _ _ _ _ _ _ HFC) as [HAnn HCod].
    pose proof (span_symmetric _ _ _ _ HAnn) as HAnnBack.
    assert (HOut : span (1+(j+k)) (C ◁ target u) T).
    { eapply span_transitive; [apply fixed_body_span,span_symmetric,instruction_span |].
      eapply span_transitive; [apply span_replace; exact HCod | exact HE]. }
    destruct (bounded_span _ _ _ _ (R+1) (field_bound M)
      HAnnBack ltac:(lia) ltac:(lia) ltac:(lia)) as [d [Hd Md]].
    destruct (bounded_span _ _ _ _ (R+1) (field_bound M)
      HOut ltac:(lia) HTy ltac:(lia)) as [e [He Me]].
    change (equality_mass d <= equality_bound R M) in Md.
    change (equality_mass e <= equality_bound R M) in Me.
    pose (Q := beta_packet PA PB' PU' PC d Hd e He).
    exists Q; split; [apply beta_packet_cached; [exact CB' | apply cached_core,CU'] | split].
    + unfold Q; eapply budget_mono.
      * apply beta_budget; [exact HA | exact HB' | exact HU' | exact HPC | exact HAnnBack | exact HOut].
      * clear - HK HJ; cbn [weight]; nia.
    + split.
      * eapply Nat.le_trans; [apply beta_height |].
        clear - DB' DU' DA DF HD DPC; cbn [weight]; nia.
      * eapply Nat.le_trans.
        { apply beta_mass_fields with (B:=field_bound M) (E:=equality_bound R M) (C:=coefficient R M); lia. }
        eapply Nat.le_trans.
        { apply substitution_envelope; [exact MB' | exact MU' | lia]. }
        apply envelope_mono; cbn [weight]; lia.
Qed.

End CertificateCachedParallel.
Print Assumptions CertificateCachedParallel.instruction_cached.
