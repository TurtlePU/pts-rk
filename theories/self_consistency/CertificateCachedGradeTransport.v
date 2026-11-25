(** The three local grade obligations with cached original packet witnesses.
    The common-reduct comparison uses the explicit finite-path recurrence;
    its original-source tower comparison remains a separate obligation. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateSubstitution CertificateRenaming
  CertificatePackets CertificateMass CertificatePacketMass CertificateClassifierBounds
  CertificateSpanPackets CertificateParallelSpans CertificateBoundedUniqueness
  CertificateBetaMass CertificateHereditaryCache CertificateCacheCorrectness
  CertificateCacheViews CertificatePayloadCache CertificateParallelPackets
  CertificateCachedParallelPaths ExplicitCompilerGradeCoherence.

Module CertificateCachedGradeTransport.
Import NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution
  CertificateRenaming.CertificateRenaming
  CertificatePackets.CertificatePackets CertificateMass.CertificateMass
  CertificatePacketMass.CertificatePacketMass CertificateClassifierBounds.CertificateClassifierBounds
  CertificateSpanPackets.CertificateSpanPackets CertificateParallelSpans.CertificateParallelSpans
  CertificateBetaMass.CertificateBetaMass CertificateHereditaryCache.CertificateHereditaryCache
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateCacheViews.CertificateCacheViews
  CertificatePayloadCache.CertificatePayloadCache CertificateParallelPackets.CertificateParallelPackets
  CertificateCachedParallelPaths.CertificateCachedParallelPaths.

Lemma packet_mono n G t A (P : @CertificateFor n G t A) L K :
  bounded_packet P L -> support_limit L <= support_limit K ->
  depth_limit L <= depth_limit K -> mass_limit L <= mass_limit K -> bounded_packet P K.
Proof.
  intros [HC [HR [HD HM]]] HR' HD' HM'; split; [exact HC | split].
  - eapply budget_mono; eassumption.
  - split; lia.
Qed.

Theorem available_classifier_limits n G t A (P : @CertificateFor n G t A) H L :
  valid_environment G H -> bounded_packet P L -> payloads (raw P) ->
  exists r (PC : CertificateFor G A (𝓤 r)), bounded_packet PC L.
Proof.
  intros HH [HC [HR [HD HM]]] HS.
  destruct (available_cached_classifier _ _ _ _ P H (support_limit L) HH (conj HC HS) HR)
    as [r [PC [CC [RC [DC [MC EC]]]]]].
  exists r,PC; split; [exact CC | split; [exact RC | split; lia]].
Qed.

Definition substitution_limits L := {|
  support_limit := 2*support_limit L;
  depth_limit := 2*depth_limit L;
  mass_limit := 20*(mass_limit L+1)^3
|}.

Lemma substitution_enlarges L :
  support_limit L <= support_limit (substitution_limits L) /\
  depth_limit L <= depth_limit (substitution_limits L) /\
  mass_limit L <= mass_limit (substitution_limits L).
Proof. cbn [substitution_limits support_limit depth_limit mass_limit Nat.pow]; nia. Qed.

Theorem substitution_bounded n G A t T u
  (P : @CertificateFor (S n) (G & A) t T) (Q : CertificateFor G u A) L :
  bounded_packet P L -> bounded_packet Q L -> context_mass G <= mass_limit L ->
  bounded_packet (substitution_certificate P Q) (substitution_limits L).
Proof.
  intros [CP [RP [DP MP]]] [CQ [RQ [DQ MQ]]] HG.
  split; [apply substituted_cached; [exact CP | apply cached_core,CQ] | split].
  - eapply budget_mono; [apply substitution_budget; eassumption | cbn [substitution_limits support_limit]; lia].
  - split.
    + cbn [substitution_certificate raw]; eapply Nat.le_trans with
        (m:=height (raw P)+height (raw Q)).
      * apply replaced_height; intro i; dependent elimination i as [fzero | fsucc j];
          cbn [fin_match variable_certificate raw height]; lia.
      * cbn [substitution_limits depth_limit]; lia.
    + pose proof (typed_subject_mass _ _ _ _ Q) as NU.
      eapply Nat.le_trans; [apply substitution_packet_mass |].
      eapply Nat.le_trans with (m:=mass_limit L*
        (mass_limit L+mass_limit L+3+(mass_limit L+1)*mass_limit L)).
      * apply Nat.mul_le_mono; [exact MP |].
        apply Nat.add_le_mono; [lia | apply Nat.mul_le_mono; lia].
      * cbn [substitution_limits mass_limit Nat.pow]; nia.
Qed.

Theorem variable_classifier n G i T a
  (PD : @CertificateFor n G (G !! i) (𝓤 a)) (PV : CertificateFor G (var i) T) H L :
  valid_environment G H -> bounded_packet PD L -> bounded_packet PV L -> payloads (raw PV) ->
  context_mass G <= mass_limit L -> exists PC : CertificateFor G T (𝓤 a), bounded_packet PC L.
Proof.
  intros HH HD HV HS HG.
  destruct (available_classifier_limits _ _ _ _ PV H L HH HV HS) as [r [PC HC]].
  assert (HE : span (support_limit L) (G !! i) T).
  { replace (support_limit L) with (0+support_limit L) by lia.
    apply ExplicitCompilerGradeCoherence.ExplicitCompilerGradeCoherence.packet_type_comparison
      with (P:=variable_certificate G i) (Q:=PV).
    - apply variable_budget.
    - exact (proj1 (proj2 HV)). }
  pose proof (classifier_grade _ _ _ _ _ _ _ PD PC H L HE HH HD HC HG) as E.
  subst r; exists PC; exact HC.
Qed.

Lemma weaken_bounded n G t T (P : @CertificateFor n G t T) A L :
  bounded_packet P L -> bounded_packet (weaken_packet P A) L.
Proof.
  intros [HC [HR [HD HM]]]; split.
  - apply (proj2 (renamed_cache _ _ _ _)),HC.
  - split; [apply weaken_budget,HR |].
    cbn [weaken_packet raw]; rewrite renamed_height,certificate_rename_mass; auto.
Qed.

Theorem unshrink_bounded m : forall n (G : Ctx nat (S m+n)) t T
  (P : CertificateFor (shrink G) t T) L,
  bounded_packet P L -> exists Q : CertificateFor G (rename up t) (rename up T), bounded_packet Q L.
Proof.
  induction m; intros n G; dependent elimination G; intros x X P L HP.
  - exists (weaken_packet P t); apply weaken_bounded,HP.
  - rewrite <- (shift_up (m:=S m) x), <- (shift_up (m:=S m) X).
    destruct (IHm _ _ x X P L HP) as [Q HQ].
    exists (weaken_packet Q t); apply weaken_bounded,HQ.
Qed.

Theorem selected_classifier_grade m n (G : Ctx nat (S m+n)) T a
  (PD : CertificateFor (shrink G) (squeeze G) (𝓤 a))
  (PV : CertificateFor G (var division) T) H L :
  valid_environment G H -> bounded_packet PD L -> bounded_packet PV L -> payloads (raw PV) ->
  context_mass G <= mass_limit L -> exists PC : CertificateFor G T (𝓤 a), bounded_packet PC L.
Proof.
  intros HH HD HV HS HG.
  assert (HDecl : exists PD' : CertificateFor G (G !! division) (𝓤 a), bounded_packet PD' L).
  { rewrite <- squeeze_prop; exact (unshrink_bounded _ _ _ _ _ PD L HD). }
  destruct HDecl as [PD' HD'].
  apply variable_classifier with (PD:=PD') (PV:=PV) (H:=H); assumption.
Qed.

Theorem application_classifier_bound r n G f x T A B s k
  (PT : @CertificateFor n G (app f x) T) (PX : CertificateFor G x A)
  (PP : CertificateFor G (Π A B) (𝓤 s)) H L :
  valid_environment G H -> bounded_packet PT L -> payloads (raw PT) ->
  bounded_packet PX L -> bounded_packet PP L -> context_mass G <= mass_limit L ->
  span k T (B ◁ x) -> s <= r ->
  exists b (PC : CertificateFor G T (𝓤 b)), b <= r /\ bounded_packet PC L.
Proof.
  intros HH HT HPL HX HPP HG HE Hsr.
  destruct HPP as [CPP [RPP [DPP MPP]]].
  destruct (product_cached_view _ _ _ _ _ PP (support_limit L) (cached_core _ _ CPP) RPP)
    as [a [b [PA [PB [j [HJ [RA [RB [HSort [DA [DB [MAB [CA CB]]]]]]]]]]]]].
  apply CertificateBoundedUniqueness.CertificateBoundedUniqueness.span_sort_rigid in HSort.
  assert (HPB : bounded_packet PB L).
  { split; [exact CB | split].
    - eapply budget_mono; [exact RB | lia].
    - split; lia. }
  pose proof (substitution_bounded _ _ _ _ _ _ PB PX L HPB HX HG) as HPS.
  destruct (available_classifier_limits _ _ _ _ PT H L HH HT HPL) as [q [PC HPC]].
  destruct (substitution_enlarges L) as [ER [ED EM]].
  pose proof (packet_mono _ _ _ _ PC _ _ HPC ER ED EM) as HPC'.
  pose proof (classifier_grade _ _ _ _ _ _ _ PC (substitution_certificate PB PX)
    H (substitution_limits L) HE HH HPC' HPS ltac:(lia)) as E.
  subst q; exists b,PC; split; [lia | exact HPC].
Qed.

Definition cast_limits L := {|
  support_limit := 2*support_limit L;
  depth_limit := S (depth_limit L);
  mass_limit := mass_limit L+4*(mass_limit L^2+mass_limit L+1)+
    span_mass_bound (support_limit L) (mass_limit L^2+mass_limit L+1)+1
|}.

Theorem lambda_inputs_bounded k n G Ann body A B u s
  (PF : @CertificateFor n G (lam Ann body) (Π A B))
  (PU : CertificateFor G u A) (PP : CertificateFor G (Π A B) (𝓤 s)) H L :
  valid_environment G H -> bounded_packet PF L -> bounded_packet PU L -> bounded_packet PP L ->
  context_mass G <= mass_limit L -> s <= S k ->
  exists a C (PA : CertificateFor G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
    (PU' : CertificateFor G u Ann),
    a <= k /\ bounded_packet PA L /\ bounded_packet PB L /\ bounded_packet PU' (cast_limits L).
Proof.
  intros HH [CF [RF [DF MF]]] [CU [RU [DU MU]]] [CP [RP [DP MP]]] HG HS.
  destruct (product_cached_view _ _ _ _ _ PP (support_limit L) (cached_core _ _ CP) RP)
    as [a [b [PA [PB [j [HJ [RA [RB [HSort [DA [DB [MAB [CA CB]]]]]]]]]]]]].
  apply CertificateBoundedUniqueness.CertificateBoundedUniqueness.span_sort_rigid in HSort.
  destruct (lambda_cached_view _ _ _ _ _ PF (support_limit L) (cached_core _ _ CF) RF)
    as [c [C [PAnn [PBody [l [HL [RAnn [RBody [HE [DAnn [DBody [MAnnBody [CAnn CBody]]]]]]]]]]]]].
  destruct (product_projection _ _ _ _ _ _ HE) as [HDomain HCodomain].
  assert (HPA : bounded_packet PA L).
  { split; [exact CA | split; [eapply budget_mono; [exact RA | lia] | split; lia]]. }
  assert (HPAnn : bounded_packet PAnn L).
  { split; [exact CAnn | split; [eapply budget_mono; [exact RAnn | lia] | split; lia]]. }
  pose proof (classifier_grade _ _ _ _ _ _ _ PAnn PA H L HDomain HH HPAnn HPA HG) as E.
  subst c.
  destruct (typed_fields _ _ _ _ PU (mass_limit L) MU) as [NU NA].
  pose proof (typed_subject_mass _ _ _ _ PAnn) as NAnn.
  pose proof (span_symmetric _ _ _ _ HDomain) as HBack.
  destruct (bounded_span _ _ _ _ (support_limit L) (mass_limit L^2+mass_limit L+1)
    HBack HL ltac:(lia) ltac:(lia)) as [d [Hd Md]].
  pose (PU' := conversion_certificate PU PAnn d Hd).
  exists a,C,PAnn,PBody,PU'; split; [lia | split; [exact HPAnn | split]].
  - split; [exact CBody | split; [eapply budget_mono; [exact RBody | lia] | split; lia]].
  - split; [apply cached_core,CU | split].
    + eapply budget_mono; [apply conversion_budget; [exact RU | exact RAnn | exact HBack] |].
      cbn [cast_limits support_limit]; lia.
    + split.
      * unfold PU'; cbn [conversion_certificate raw height cast_limits depth_limit]; lia.
      * eapply Nat.le_trans; [apply conversion_mass with
          (B:=mass_limit L^2+mass_limit L+1)
          (E:=span_mass_bound (support_limit L) (mass_limit L^2+mass_limit L+1)); lia |].
        cbn [cast_limits mass_limit]; lia.
Qed.

End CertificateCachedGradeTransport.
Print Assumptions CertificateCachedGradeTransport.available_classifier_limits.
Print Assumptions CertificateCachedGradeTransport.substitution_bounded.
Print Assumptions CertificateCachedGradeTransport.variable_classifier.
Print Assumptions CertificateCachedGradeTransport.unshrink_bounded.
Print Assumptions CertificateCachedGradeTransport.selected_classifier_grade.
Print Assumptions CertificateCachedGradeTransport.application_classifier_bound.
Print Assumptions CertificateCachedGradeTransport.lambda_inputs_bounded.
