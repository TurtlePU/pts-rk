(** All five original annotated parallel cases, with equality-independent
    typing-structure bounds. K bounds the CURRENT source term; it is kept
    separate from expanded certificate structure M throughout recursion. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds Rank Literals.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateSubstitution
  CertificateEqualityOperations CertificatePackets CertificateClassifierErasure
  CertificateClassifierBounds CertificateMass CertificatePacketMass CertificateSpanBudget
  CertificateConversionBounds CertificateParallelTraces CertificateParallelSpans
  CertificateSpanPackets CertificateBetaTransport CertificateBetaMass
  CertificateHereditaryCache CertificateCacheCorrectness CertificateCacheViews
  CertificateCachedBeta CertificateParallelResource CertificateParallelPackets
  CertificateStructureMass CertificateStructurePackets CertificateStructureViews CertificateStructureResource CertificateStructureRanks CertificateRankBounds CertificateSpanRanks.

From PTSrk.SelfConsistency Require Import CertificateSkeletonTransport CertificateSkeletonViews
  CertificateSkeletonPackets CertificateTypingSkeleton.

Module CertificateRankedParallel.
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
  CertificateParallelPackets.CertificateParallelPackets
  CertificateStructureMass.CertificateStructureMass CertificateStructurePackets.CertificateStructurePackets
  CertificateStructureViews.CertificateStructureViews CertificateStructureResource.CertificateStructureResource
  CertificateStructureRanks.CertificateStructureRanks CertificateRankBounds.CertificateRankBounds RankEstimate.

Theorem instruction_cached_exact n (s : instruction n) :
  forall G T (P : CertificateFor G (source s) T) H R M D K J,
  valid_environment G H -> cached (raw P) -> budget P R ->
  structure_mass (raw P)+context_mass G+nodes (source s) <= M ->
  nodes (source s) <= K -> height (raw P) <= D ->
  context_rank G<=J -> transport_rank (raw P)<=J ->
  exists P' : CertificateFor G (target s) T,
    CertificateSkeletonTransport.visit s G (raw P)=Some (CertificateTypingSkeleton.strip (raw P')) /\
    transport_rank (raw P')<=J /\ cached (raw P') /\ budget P' (4*weight s*(R+1)) /\
    height (raw P') <= 4*weight s*(D+2) /\
    structure_mass (raw P') <= mass_envelope (weight s) (coefficient M K).
Proof.
  induction s as [n t|n a IHa b IHb|n a IHa b IHb|
    n f IHf u IHu|n Ann b IHb u IHu];
    intros G T P H R M D K J HH HP HR HM HN HD JG JP;
    cbn [source target] in *.
  all: pose proof (coefficient_bound M K) as Hcoef.
  all: destruct (field_bounds M K) as [BF0 [BF1 [BF2 [BF3 BF4]]]].
  all: pose proof (field_pair_bound M K) as BF5.
  - exists P; split; [reflexivity|]. split; [exact JP|]. split; [exact HP | split].
    + eapply budget_mono; [exact HR | cbn [weight]; nia].
    + split; [cbn [weight]; nia |].
      eapply Nat.le_trans; [|apply envelope_inflation]; lia.
  - destruct (available_graded_classifier _ _ _ _ P H R J HH HP HR JP)
      as [r [PC [HPC [DPC [MPC [JPC [Jr EC]]]]]]].
    destruct (product_graded_view_exact _ _ _ _ _ P R J (cached_core _ _ HP) HR JP)
      as [i [j [PA [PB [k [EP [HK [HA [HB [HE [DA [DB [MAB [CA [CB [JPA [JPB Ji]]]]]]]]]]]]]]]]].
    pose proof (packet_subject_rank _ _ _ _ PC) as JT.
    pose proof (packet_subject_rank _ _ _ _ P) as JS.
    pose proof (parallel_literal _ _ _ (instruction_sound _ a)) as JAt.
    pose proof (packet_type_rank _ _ _ _ PB) as JBt.
    assert (JGext : context_rank (G & source a)<=J).
    { pose proof (packet_subject_rank _ _ _ _ PA); cbn [context_rank]; lia. }
    cbn [nodes] in HM,HN.
    destruct (IHa G _ PA H R M D K J HH CA
      (budget_mono _ _ _ _ PA _ R HA ltac:(lia)) ltac:(lia) ltac:(lia) ltac:(lia) JG JPA)
      as [PA' [EPA' [JPA' [CA' [HA' [DA' MA']]]]]].
    destruct (IHb _ _ PB (extend H i (raw PA)) R M D K J
      (extended_valid _ _ _ _ _ _ HH (raw_checked PA)) CB
      (budget_mono _ _ _ _ PB _ R HB ltac:(lia)) ltac:(cbn [context_mass]; lia) ltac:(lia) ltac:(lia) JGext JPB)
      as [PB' [EPB' [JPB' [CB' [HB' [DB' MB']]]]]].
    pose proof (typed_subject_mass _ _ _ _ PA) as NA.
    pose proof (typed_subject_mass _ _ _ _ PC) as NT.
    pose proof (instruction_fields _ a K ltac:(lia)) as NA'.
    pose proof (instruction_fields _ b K ltac:(lia)) as NB'.
    pose proof (instruction_fields _ (Product a b) K ltac:(cbn [source nodes]; lia)) as NP'.
    cbn [target] in NP'.
    pose proof (packet_subject_rank _ _ _ _ PA) as JA.
    destruct (CertificateSpanRanks.span_witness _ _ _ _ J
      (instruction_span _ a) ltac:(lia) ltac:(lia)) as [d [Hd Jd]].
    destruct (CertificateSpanRanks.span_witness _ _ _ _ J HE
      ltac:(cbn [maxRankLiteral]; lia) ltac:(lia)) as [e [He Je]].
    pose (PB'' := binder_certificate PA d Hd PB').
    pose (Q := conversion_certificate (product_certificate PA' PB'') PC e He).
    assert (JB'' : transport_rank (raw PB'')<=J).
    { apply CertificateStructureRanks.binder_packet_rank; try assumption; lia. }
    assert (CB'' : cached (raw PB'')) by (apply binder_cached,CB').
    assert (HB'' : budget PB'' (4*weight b*(R+1)+Nat.max 1 R)).
    { apply binder_budget; [exact HB' | eapply budget_mono; [exact HA | lia] | apply instruction_span]. }
    pose proof (binder_height _ _ _ _ _ _ _ PA d Hd PB') as DB''.
    assert (MB'' : structure_mass (raw PB'') <=
      structure_mass (raw PB')*(structure_mass (raw PB')+coefficient M K)).
    { apply binder_mass with (B:=field_bound M K); lia. }
    exists Q; split.
    { cbn [CertificateSkeletonTransport.visit]; unfold CertificateSkeletonTransport.product_fields.
      rewrite (CertificateSkeletonViews.stored_execution _ (raw P) G H HP),(EC G H),
        CertificateSkeletonViews.head_peel,EP,EPA',EPB'.
      rewrite (proj2 (proj2 (raw_checked P))).
      unfold Q; rewrite <-CertificateSkeletonPackets.convert_agreement;
        cbn [product_certificate raw CertificateTypingSkeleton.strip].
      rewrite (CertificateSkeletonPackets.binder_agreement _ _ _ _ _ _ _ PA d Hd PB'); reflexivity. }
    split.
    { unfold Q; apply conversion_rank; [apply product_rank; assumption|exact JPC|exact Je]. }
    split.
    { change (cached (raw PA') /\ cached (raw PB'')); auto. }
    split.
    + unfold Q; eapply budget_mono.
      * apply conversion_budget; [apply product_budget; eassumption | exact HPC | exact HE].
      * cbn [weight]; nia.
    + split.
      * unfold Q; cbn [conversion_certificate product_certificate raw height].
        fold PB'' in DB''; cbn [weight]; nia.
      * assert (MQ : structure_mass (raw Q) <=
          structure_mass (raw PB')*(structure_mass (raw PB')+coefficient M K)+
          structure_mass (raw PA')+coefficient M K).
        { pose proof (conversion_mass _ _ _ _ _ _ (product_certificate PA' PB'') PC e He
            (field_bound M K) ltac:(lia)
            ltac:(cbn [nodes]; lia) ltac:(lia) ltac:(lia)) as HX.
          fold Q in HX; cbn [product_certificate raw structure_mass] in HX; lia. }
        eapply Nat.le_trans; [exact MQ |].
        eapply Nat.le_trans; [apply binder_envelope; [exact MB' | exact MA'] |].
        apply envelope_mono; cbn [weight]; lia.
  - destruct (available_graded_classifier _ _ _ _ P H R J HH HP HR JP)
      as [r [PC [HPC [DPC [MPC [JPC [Jr EC]]]]]]].
    destruct (lambda_graded_view_exact _ _ _ _ _ P R J (cached_core _ _ HP) HR JP)
      as [i [C [PA [PB [k [EP [HK [HA [HB [HE [DA [DB [MAB [CA [CB [JPA [JPB Ji]]]]]]]]]]]]]]]]].
    pose proof (packet_subject_rank _ _ _ _ PC) as JT.
    pose proof (packet_subject_rank _ _ _ _ P) as JS.
    pose proof (parallel_literal _ _ _ (instruction_sound _ a)) as JAt.
    pose proof (packet_type_rank _ _ _ _ PB) as JBt.
    assert (JGext : context_rank (G & source a)<=J).
    { pose proof (packet_subject_rank _ _ _ _ PA); cbn [context_rank]; lia. }
    cbn [nodes] in HM,HN.
    destruct (IHa G _ PA H R M D K J HH CA
      (budget_mono _ _ _ _ PA _ R HA ltac:(lia)) ltac:(lia) ltac:(lia) ltac:(lia) JG JPA)
      as [PA' [EPA' [JPA' [CA' [HA' [DA' MA']]]]]].
    destruct (IHb _ _ PB (extend H i (raw PA)) R M D K J
      (extended_valid _ _ _ _ _ _ HH (raw_checked PA)) CB
      (budget_mono _ _ _ _ PB _ R HB ltac:(lia)) ltac:(cbn [context_mass]; lia) ltac:(lia) ltac:(lia) JGext JPB)
      as [PB' [EPB' [JPB' [CB' [HB' [DB' MB']]]]]].
    destruct (typed_fields _ _ _ _ PB M ltac:(lia)) as [NB NC].
    pose proof (typed_subject_mass _ _ _ _ PA) as NA.
    pose proof (typed_subject_mass _ _ _ _ PC) as NT.
    pose proof (instruction_fields _ a K ltac:(lia)) as NA'.
    pose proof (instruction_fields _ b K ltac:(lia)) as NB'.
    pose proof (instruction_fields _ (Lambda a b) K ltac:(cbn [source nodes]; lia)) as NP'.
    cbn [target] in NP'.
    assert (HTy : nodes (Π (target a) C) <= field_bound M K) by (cbn [nodes]; lia).
    assert (HOut : span (1+k) (Π (target a) C) T).
    { eapply span_transitive; [|exact HE].
      change (span (Nat.max 1 0) (Π (target a) C) (Π (source a) C)).
      apply product_span; [apply span_symmetric,instruction_span | apply span_reflexive]. }
    pose proof (packet_subject_rank _ _ _ _ PA) as JA.
    destruct (CertificateSpanRanks.span_witness _ _ _ _ J
      (instruction_span _ a) ltac:(lia) ltac:(lia)) as [d [Hd Jd]].
    destruct (CertificateSpanRanks.span_witness _ _ _ _ J HOut
      ltac:(cbn [maxRankLiteral]; lia) ltac:(lia)) as [e [He Je]].
    pose (PB'' := binder_certificate PA d Hd PB').
    pose (Q := conversion_certificate (lambda_certificate PA' PB'') PC e He).
    assert (JB'' : transport_rank (raw PB'')<=J).
    { apply CertificateStructureRanks.binder_packet_rank; try assumption; lia. }
    assert (CB'' : cached (raw PB'')) by (apply binder_cached,CB').
    assert (HB'' : budget PB'' (4*weight b*(R+1)+Nat.max 1 R)).
    { apply binder_budget; [exact HB' | eapply budget_mono; [exact HA | lia] | apply instruction_span]. }
    pose proof (binder_height _ _ _ _ _ _ _ PA d Hd PB') as DB''.
    assert (MB'' : structure_mass (raw PB'') <=
      structure_mass (raw PB')*(structure_mass (raw PB')+coefficient M K)).
    { apply binder_mass with (B:=field_bound M K); lia. }
    exists Q; split.
    { cbn [CertificateSkeletonTransport.visit]; unfold CertificateSkeletonTransport.lambda_fields.
      rewrite (CertificateSkeletonViews.stored_execution _ (raw P) G H HP),(EC G H),
        CertificateSkeletonViews.head_peel,EP,EPA',EPB'.
      rewrite (proj2 (proj2 (raw_checked P))).
      unfold Q; rewrite <-CertificateSkeletonPackets.convert_agreement;
        cbn [lambda_certificate raw CertificateTypingSkeleton.strip].
      rewrite (CertificateSkeletonPackets.binder_agreement _ _ _ _ _ _ _ PA d Hd PB'); reflexivity. }
    split.
    { unfold Q; apply conversion_rank; [apply lambda_rank; assumption|exact JPC|exact Je]. }
    split.
    { change (cached (raw PA') /\ cached (raw PB'')); auto. }
    split.
    + unfold Q; eapply budget_mono.
      * apply conversion_budget; [apply lambda_budget; eassumption | exact HPC | exact HOut].
      * cbn [weight]; nia.
    + split.
      * unfold Q; cbn [conversion_certificate lambda_certificate raw height].
        fold PB'' in DB''; cbn [weight]; nia.
      * assert (MQ : structure_mass (raw Q) <=
          structure_mass (raw PB')*(structure_mass (raw PB')+coefficient M K)+
          structure_mass (raw PA')+coefficient M K).
        { pose proof (conversion_mass _ _ _ _ _ _ (lambda_certificate PA' PB'') PC e He
            (field_bound M K) ltac:(lia) HTy ltac:(lia) ltac:(lia)) as HX.
          fold Q in HX; cbn [lambda_certificate raw structure_mass] in HX; lia. }
        eapply Nat.le_trans; [exact MQ |].
        eapply Nat.le_trans; [apply binder_envelope; [exact MB' | exact MA'] |].
        apply envelope_mono; cbn [weight]; lia.
  - destruct (available_graded_classifier _ _ _ _ P H R J HH HP HR JP)
      as [r [PC [HPC [DPC [MPC [JPC [Jr EC]]]]]]].
    destruct (application_graded_view_exact _ _ _ _ _ P R J (cached_core _ _ HP) HR JP)
      as [A [B [PF [PU [k [EP [HK [HF [HU [HE [DF [DU [MFU [CF [CU [JPF JPU]]]]]]]]]]]]]]]].
    pose proof (packet_subject_rank _ _ _ _ PC) as JT.
    pose proof (packet_type_rank _ _ _ _ PF) as JAB.
    pose proof (packet_subject_rank _ _ _ _ PU) as JU.
    pose proof (parallel_literal _ _ _ (instruction_sound _ u)) as JUt.
    cbn [maxRankLiteral] in JAB.
    cbn [nodes] in HM,HN.
    destruct (IHf G _ PF H R M D K J HH CF
      (budget_mono _ _ _ _ PF _ R HF ltac:(lia)) ltac:(lia) ltac:(lia) ltac:(lia) JG JPF)
      as [PF' [EPF' [JPF' [CF' [HF' [DF' MF']]]]]].
    destruct (IHu G _ PU H R M D K J HH CU
      (budget_mono _ _ _ _ PU _ R HU ltac:(lia)) ltac:(lia) ltac:(lia) ltac:(lia) JG JPU)
      as [PU' [EPU' [JPU' [CU' [HU' [DU' MU']]]]]].
    destruct (typed_fields _ _ _ _ PF M ltac:(lia)) as [NF NAB]; cbn [nodes] in NAB.
    pose proof (typed_subject_mass _ _ _ _ PC) as NT.
    pose proof (instruction_fields _ f K ltac:(lia)) as NF'.
    pose proof (instruction_fields _ u K ltac:(lia)) as NU'.
    pose proof (instruction_fields _ (Application f u) K ltac:(cbn [source nodes]; lia)) as NP'.
    cbn [target] in NP'.
    assert (HTy : nodes (B ◁ target u) <= field_bound M K).
    { eapply Nat.le_trans; [apply nodes_subst |].
      eapply Nat.le_trans with (m:=M^2*2^K);
        [apply Nat.mul_le_mono; [lia | exact NU'] | exact BF4]. }
    assert (HOut : span (1+k) (B ◁ target u) T).
    { eapply span_transitive; [apply fixed_body_span,span_symmetric,instruction_span | exact HE]. }
    pose proof (literal_subst B (target u)) as JSu.
    destruct (CertificateSpanRanks.span_witness _ _ _ _ J HOut
      ltac:(lia) ltac:(lia)) as [e [He Je]].
    pose (Q := conversion_certificate (application_certificate PF' PU') PC e He).
    exists Q; split.
    { cbn [CertificateSkeletonTransport.visit]; unfold CertificateSkeletonTransport.application_fields.
      rewrite (CertificateSkeletonViews.stored_execution _ (raw P) G H HP),(EC G H),
        CertificateSkeletonViews.head_peel,EP,EPF',EPU'.
      rewrite (proj2 (proj2 (raw_checked P))); reflexivity. }
    split.
    { unfold Q; apply conversion_rank; [apply application_rank; assumption|exact JPC|exact Je]. }
    split.
    { change (cached (raw PF') /\ cached (raw PU')); auto. }
    split.
    + unfold Q; eapply budget_mono.
      * apply conversion_budget; [apply application_budget; eassumption | exact HPC | exact HOut].
      * cbn [weight]; nia.
    + split.
      * unfold Q; cbn [conversion_certificate application_certificate raw height weight]; nia.
      * assert (MQ : structure_mass (raw Q) <=
          structure_mass (raw PF')+structure_mass (raw PU')+coefficient M K).
        { pose proof (conversion_mass _ _ _ _ _ _ (application_certificate PF' PU') PC e He
            (field_bound M K) ltac:(lia) HTy ltac:(lia) ltac:(lia)) as HX.
          fold Q in HX; cbn [application_certificate raw structure_mass] in HX; lia. }
        eapply Nat.le_trans; [exact MQ | apply sum_envelope; assumption].
  - destruct (available_graded_classifier _ _ _ _ P H R J HH HP HR JP)
      as [r [PC [HPC [DPC [MPC [JPC [Jr EC]]]]]]].
    destruct (application_graded_view_exact _ _ _ _ _ P R J (cached_core _ _ HP) HR JP)
      as [A [B [PF [PU [k [EP [HK [HF [HU [HE [DF [DU [MFU [CF [CU [JPF JPU]]]]]]]]]]]]]]]].
    destruct (lambda_graded_view_exact _ _ _ _ _ PF (R-k) J (cached_core _ _ CF) HF JPF)
      as [i [C [PA [PB [j [EF [HJ [HA [HB [HFC [DA [DB [MAB [CA [CB [JPA [JPB Ji]]]]]]]]]]]]]]]]].
    pose proof (packet_subject_rank _ _ _ _ PC) as JT.
    pose proof (packet_subject_rank _ _ _ _ PA) as JAnn.
    pose proof (packet_type_rank _ _ _ _ PB) as JC.
    pose proof (packet_type_rank _ _ _ _ PU) as JA.
    pose proof (packet_subject_rank _ _ _ _ PU) as JU.
    pose proof (parallel_literal _ _ _ (instruction_sound _ u)) as JUt.
    assert (JGext : context_rank (G & Ann)<=J) by (cbn [context_rank]; lia).
    cbn [nodes] in HM,HN.
    destruct (IHb _ _ PB (extend H i (raw PA)) R M D K J
      (extended_valid _ _ _ _ _ _ HH (raw_checked PA)) CB
      (budget_mono _ _ _ _ PB _ R HB ltac:(lia)) ltac:(cbn [context_mass]; lia) ltac:(lia) ltac:(lia) JGext JPB)
      as [PB' [EPB' [JPB' [CB' [HB' [DB' MB']]]]]].
    destruct (IHu G _ PU H R M D K J HH CU
      (budget_mono _ _ _ _ PU _ R HU ltac:(lia)) ltac:(lia) ltac:(lia) ltac:(lia) JG JPU)
      as [PU' [EPU' [JPU' [CU' [HU' [DU' MU']]]]]].
    destruct (typed_fields _ _ _ _ PB M ltac:(lia)) as [NB NC].
    destruct (typed_fields _ _ _ _ PU M ltac:(lia)) as [NU NA].
    pose proof (typed_subject_mass _ _ _ _ PA) as NAnn.
    pose proof (typed_subject_mass _ _ _ _ PC) as NT.
    pose proof (instruction_fields _ u K ltac:(lia)) as NU'.
    pose proof (instruction_fields _ (Beta Ann b u) K ltac:(cbn [source nodes]; lia)) as NP'.
    cbn [target] in NP'.
    assert (HTy : nodes (C ◁ target u) <= field_bound M K).
    { eapply Nat.le_trans; [apply nodes_subst |].
      eapply Nat.le_trans; [apply Nat.mul_le_mono; [exact NC | exact NU'] | exact BF4]. }
    destruct (product_projection _ _ _ _ _ _ HFC) as [HAnn HCod].
    pose proof (span_symmetric _ _ _ _ HAnn) as HAnnBack.
    assert (HOut : span (1+(j+k)) (C ◁ target u) T).
    { eapply span_transitive; [apply fixed_body_span,span_symmetric,instruction_span |].
      eapply span_transitive; [apply span_replace; exact HCod | exact HE]. }
    destruct (CertificateSpanRanks.span_witness _ _ _ _ J HAnnBack
      ltac:(lia) ltac:(lia)) as [d [Hd Jd]].
    pose proof (literal_subst C (target u)) as JSu.
    destruct (CertificateSpanRanks.span_witness _ _ _ _ J HOut
      ltac:(lia) ltac:(lia)) as [e [He Je]].
    pose (Q := beta_packet PA PB' PU' PC d Hd e He).
    exists Q; split.
    { cbn [CertificateSkeletonTransport.visit];
      unfold CertificateSkeletonTransport.application_fields,CertificateSkeletonTransport.lambda_fields.
      rewrite (CertificateSkeletonViews.stored_execution _ (raw P) G H HP),(EC G H),
        CertificateSkeletonViews.head_peel,EP,CertificateSkeletonViews.head_peel,EF,EPB',EPU'.
      rewrite (proj2 (proj2 (raw_checked P))).
      unfold Q,beta_packet; rewrite <-CertificateSkeletonPackets.convert_agreement,
        <-CertificateSkeletonPackets.substitute_agreement; reflexivity. }
    split.
    { apply beta_rank; assumption. }
    split; [apply beta_packet_cached; [exact CB' | apply cached_core,CU'] | split].
    + unfold Q; eapply budget_mono.
      * apply beta_budget; [exact HA | exact HB' | exact HU' | exact HPC | exact HAnnBack | exact HOut].
      * clear - HK HJ; cbn [weight]; nia.
    + split.
      * eapply Nat.le_trans; [apply beta_height |].
        clear - DB' DU' DA DF HD DPC; cbn [weight]; nia.
      * eapply Nat.le_trans.
        { apply beta_mass_fields with (B:=field_bound M K) (C:=coefficient M K); lia. }
        eapply Nat.le_trans.
        { apply substitution_envelope; [exact MB' | exact MU' | lia]. }
        apply envelope_mono; cbn [weight]; lia.
Qed.

Theorem instruction_cached n (s : instruction n) :
  forall G T (P : CertificateFor G (source s) T) H R M D K J,
  valid_environment G H -> cached (raw P) -> budget P R ->
  structure_mass (raw P)+context_mass G+nodes (source s) <= M ->
  nodes (source s) <= K -> height (raw P) <= D ->
  context_rank G<=J -> transport_rank (raw P)<=J ->
  exists P' : CertificateFor G (target s) T,
    transport_rank (raw P')<=J /\ cached (raw P') /\ budget P' (4*weight s*(R+1)) /\
    height (raw P') <= 4*weight s*(D+2) /\
    structure_mass (raw P') <= mass_envelope (weight s) (coefficient M K).
Proof.
  intros G T P H R M D K J HH HP HR HM HN HD JG JP.
  destruct (instruction_cached_exact n s G T P H R M D K J HH HP HR HM HN HD JG JP)
    as [Q [EQ HQ]].
  exists Q; exact HQ.
Qed.

End CertificateRankedParallel.
Print Assumptions CertificateRankedParallel.instruction_cached_exact.
Print Assumptions CertificateRankedParallel.instruction_cached.
