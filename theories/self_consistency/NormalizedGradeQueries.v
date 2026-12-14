(** The producer's local classifier comparisons use independent auxiliary
    coherence. Retained original premises are reused; lambda casts are built
    by bounded normal-order comparison, without expanded span transport. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context DefEq.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes CertificateSerialization CertificateAdequacy
  CertificatePackets CertificateMass CertificateMassEncoding CertificateRankBounds CertificatePacketRanks
  CertificatePacketMass CertificatePacketCost CertificateWorkEnvelope CertificateHereditaryCache
  CertificateSkeletonViews CertificateSkeletonEndpointCost CertificateScopedFocus CertificateRankTransport
  CertificateTypingViews CertificateEqualityOperations CertificateConversionBounds CertificateParallelSpans ReadbackSpanCoherence
  CertificateStructureMass CertificateEndpointProfiles CertificateProfileEquality NormalOrderEqualityComparison
  NormalizedCertificateCoverage NormalizedPacketOperations NormalizedTypeJudgments NormalizedTypeViews NormalizedTypeReduction
  NormalizedSourcePackets NormalizedPacketAllowance NormalizedCertificateResources NormalizedCertificateCoherence.
Module NormalizedGradeQueries.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificateMassEncoding.CertificateMassEncoding CertificateRankBounds.CertificateRankBounds
  CertificatePacketRanks.CertificatePacketRanks CertificatePacketMass.CertificatePacketMass
  CertificateHereditaryCache.CertificateHereditaryCache CertificateSkeletonViews.CertificateSkeletonViews
  CertificateScopedFocus.CertificateScopedFocus CertificateEqualityOperations.CertificateEqualityOperations
  CertificateParallelSpans.CertificateParallelSpans ReadbackSpanCoherence.ReadbackSpanCoherence
  NormalizedSourcePackets.NormalizedSourcePackets NormalizedPacketAllowance.NormalizedPacketAllowance
  NormalizedCertificateResources.NormalizedCertificateResources CertificateEndpointProfiles.CertificateEndpointProfiles
  CertificateProfileEquality.CertificateProfileEquality.

Lemma stored_bounds n (p : Certificate n) a q : stored p=Some (a,q) ->
  certificate_mass q<=certificate_mass p /\ certificate_rank q<=certificate_rank p /\ a<=certificate_rank p.
Proof. destruct p;cbn [stored];intro E;try discriminate;injection E as <- <-;
  cbn [certificate_mass certificate_rank maximum fold_right];repeat split;lia. Qed.

Theorem variable_grade n (G D : Ctx nat n) i T a (H : ContextData G D)
  (PD : CertificateFor G (G !! i) (𝓤 a)) (PV : CertificateFor G (var i) T) :
  cached (raw PV) -> exists PC : CertificateFor G T (𝓤 a),
    stored (raw PV)=Some (a,raw PC) /\
    certificate_mass (raw PC)<=certificate_mass (raw PV) /\
    certificate_rank (raw PC)<=certificate_rank (raw PV).
Proof.
  intro HC;destruct (stored_view _ _ _ _ PV HC) as [b [PC EP]].
  destruct (CertificateTypingViews.variable_view _ _ _ _ PV) as [e HE].
  pose proof (NormalizedCertificateCoherence.witnessed_grade _ _ _ _ _ _ _ _ _ _ H
    (raw_checked PD) (raw_checked PC) HE) as E;subst b.
  exists PC;split;[exact EP|];destruct (stored_bounds _ _ _ _ EP) as [HM [HR _]];auto.
Qed.

Theorem selected_grade m n (G D : Ctx nat (S m+n)) T a (H : ContextData G D)
  (PD : CertificateFor (shrink G) (squeeze G) (𝓤 a)) (PV : CertificateFor G (var division) T) :
  cached (raw PV) -> exists PC : CertificateFor G T (𝓤 a),
    stored (raw PV)=Some (a,raw PC) /\
    certificate_mass (raw PC)<=certificate_mass (raw PV) /\
    certificate_rank (raw PC)<=certificate_rank (raw PV).
Proof.
  intro HC;assert (PD' : CertificateFor G (G !! division) (𝓤 a)).
  { rewrite <-squeeze_prop;exact (CertificateRankTransport.unshrink_packet m n G _ _ PD). }
  exact (variable_grade _ G D division T a H PD' PV HC).
Qed.

Theorem application_grade n (G D : Ctx nat n) f u T A B s (H : ContextData G D)
  (PT : CertificateFor G (app f u) T) (PF : CertificateFor G f (Π A B))
  (PP : CertificateFor G (Π A B) (𝓤 s)) :
  cached (raw PT) -> exists b (PC : CertificateFor G T (𝓤 b)),
    b<=s /\ stored (raw PT)=Some (b,raw PC) /\
    certificate_mass (raw PC)<=certificate_mass (raw PT) /\
    certificate_rank (raw PC)<=certificate_rank (raw PT).
Proof.
  intro CT;destruct (stored_view _ _ _ _ PT CT) as [q [PC EC]].
  destruct (NormalizedCertificateCoverage.checked_packet _ _ _ _ _ _ H (raw_checked PT)) as [QT],
    (NormalizedCertificateCoverage.checked_packet _ _ _ _ _ _ H (raw_checked PF)) as [QF],
    (NormalizedCertificateCoverage.checked_packet _ _ _ _ _ _ H (raw_checked PP)) as [QP],
    (NormalizedCertificateCoverage.checked_packet _ _ _ _ _ _ H (raw_checked PC)) as [QC].
  destruct (NormalizedPacketOperations.product_view _ _ _ _ _ QF)
    as [[AN BN a b da db PFN PA PAN PB PBN CA CB RA RB]].
  assert (EG : type_grade QF=s).
  { exact (NormalizedTypeJudgments.grade_unique _ _ _ _ _ (raw_type_classifier QF) (packet_sorted _ _ _ _ QP)). }
  assert (EN : normal_type QF=Π AN BN).
  { exact (NormalizedTypeJudgments.type_unique _ _ _ _ _ (packet_typing QF) PFN). }
  destruct (NormalizedPacketAllowance.normal_classifier _ _ _ _ QF) as [HPN];rewrite EG,EN in HPN.
  destruct (NormalizedTypeViews.application_classifier _ _ _ _ _ _ _ _ (packet_typing QT) PFN HPN)
    as [j PJ HJ].
  destruct (NormalizedTypeReduction.readback_preserves _ _ _ _ _ _ (packet_sorted _ _ _ _ QC)
    (type_readback QT)) as [PQN].
  pose proof (NormalizedTypeJudgments.grade_unique _ _ _ _ _ PJ PQN) as EJ.
  exists q,PC;split;[lia|split;[exact EC|]].
  destruct (stored_bounds _ _ _ _ EC) as [MC [RC _]];auto.
Qed.

Lemma span_equiv n k (t u : Term nat n) : span k t u -> def_equiv nat n t u.
Proof. intros [v [HT HU]];apply def_equiv_prop;exists v;split;apply path_reduces with (k:=k);assumption. Qed.
Theorem span_compare n (G D : Ctx nat n) t u a b k R M (H : ContextData G D)
  (P : CertificateFor G t (𝓤 a)) (Q : CertificateFor G u (𝓤 b)) :
  span k t u -> certificate_rank (raw P)<=R -> certificate_rank (raw Q)<=R ->
  ContextLimit (S R) G D -> certificate_mass (raw P)<=M -> certificate_mass (raw Q)<=M ->
  exists e,fst (NormalOrderEqualityComparison.compare (endpoint_cap R M) t u)=Some e /\
    witnessed e t u /\ equality_mass e<=equality_cap (endpoint_cap R M) (endpoint_cap R M) /\
    equality_rank e<=R /\ snd (NormalOrderEqualityComparison.compare (endpoint_cap R M) t u)<=
      NormalOrderEqualityComparison.work_bound (endpoint_cap R M) (endpoint_cap R M) R n.
Proof.
  intros HE RP RQ HG MP MQ.
  pose proof (CertificateStructureMass.full_mass _ (raw P)) as SP;
    pose proof (CertificateStructureMass.full_mass _ (raw Q)) as SQ.
  destruct (capped_profiles _ _ _ (raw P) R M H (proj1 (raw_checked P)) RP HG (ltac:(lia))) as [HP _],
    (capped_profiles _ _ _ (raw Q) R M H (proj1 (raw_checked Q)) RQ HG (ltac:(lia))) as [HQ _].
  rewrite (proj1 (proj2 (raw_checked P))) in HP;rewrite (proj1 (proj2 (raw_checked Q))) in HQ.
  pose proof (packet_subject_rank _ _ _ _ P) as RT;pose proof (packet_subject_rank _ _ _ _ Q) as RU.
  exact (NormalOrderEqualityComparison.compare_profile n (endpoint_cap R M) (endpoint_cap R M) R t u
    (span_equiv _ _ _ _ HE) HP HQ (ltac:(lia)) (ltac:(lia))).
Qed.

Definition cast_run {n} fuel (u A Ann : Term nat n) a p pAnn : option (Certificate n)*nat:=
  let r:=NormalOrderEqualityComparison.compare fuel A Ann in
  (option_map (fun e=>ConversionRule u A Ann a p pAnn e) (fst r),1+snd r).
Definition cast_cap R M:=5*M+1+equality_cap (endpoint_cap R M) (endpoint_cap R M).

Theorem lambda_inputs k n (G D : Ctx nat n) Ann body A B u s R M (H : ContextData G D)
  (PF : CertificateFor G (lam Ann body) (Π A B)) (PU : CertificateFor G u A)
  (PP : CertificateFor G (Π A B) (𝓤 s)) :
  core (raw PF) -> core (raw PP) -> ContextLimit (S R) G D ->
  certificate_rank (raw PF)<=R -> certificate_rank (raw PU)<=R -> certificate_rank (raw PP)<=R ->
  certificate_mass (raw PF)<=M -> certificate_mass (raw PU)<=M -> certificate_mass (raw PP)<=M ->
  s<=S k -> exists a C (PA : CertificateFor G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
    (PU' : CertificateFor G u Ann),
    a<=k /\ head (raw PF)=AbstractionRule Ann body C a (raw PA) (raw PB) /\
    certificate_mass (raw PA)<=M /\ certificate_mass (raw PB)<=M /\
    fst (cast_run (endpoint_cap R M) u A Ann a (raw PU) (raw PA))=Some (raw PU') /\
    certificate_mass (raw PU')<=cast_cap R M /\ certificate_rank (raw PU')<=R /\
    code_size (encode_certificate (raw PU'))<=16*(R+n+cast_cap R M+1)*cast_cap R M /\
    snd (cast_run (endpoint_cap R M) u A Ann a (raw PU) (raw PA))<=
      1+NormalOrderEqualityComparison.work_bound (endpoint_cap R M) (endpoint_cap R M) R n.
Proof.
  intros CF CP HG RF RU RP MF MU MP HS.
  destruct (CertificateSkeletonViews.product_view _ _ _ _ _ PP CP)
    as [a [b [PA [PB [e [HE [EP [CA CB]]]]]]]].
  assert (ES : Nat.max (S a) b=s).
  { destruct HE as [HE [EX EY]];eapply CertificateConversionBounds.checked_sort_rigid;eassumption. }
  destruct (CertificateSkeletonViews.lambda_view _ _ _ _ _ PF CF)
    as [j [C [PAnn [PBody [d [HD [EF [CAnn CBody]]]]]]]].
  destruct (product_projection _ _ _ _ _ _ (witnessed_span _ d _ _ HD)) as [DA DC].
  pose proof (NormalizedCertificateCoherence.classifier_grade _ _ _ _ _ _ _ _ _ _ H
    (raw_checked PAnn) (raw_checked PA) DA) as EJ;subst j.
  pose proof (head_full_mass _ (raw PF)) as HMF;rewrite EF in HMF;cbn [certificate_mass] in HMF.
  pose proof (head_full_mass _ (raw PP)) as HMP;rewrite EP in HMP;cbn [certificate_mass] in HMP.
  pose proof (head_rank _ (raw PF)) as HRF;rewrite EF in HRF;cbn [certificate_rank maximum fold_right] in HRF.
  pose proof (head_rank _ (raw PP)) as HRP;rewrite EP in HRP;cbn [certificate_rank maximum fold_right] in HRP.
  destruct (span_compare n G D A Ann a a _ R M H PA PAnn (span_symmetric _ _ _ _ DA)
    (ltac:(clear - HRP RP;lia)) (ltac:(clear - HRF RF;lia)) HG
    (ltac:(clear - HMP MP;lia)) (ltac:(clear - HMF MF;lia))) as [q [EQ [WQ [MQ [RQ CQ]]]]].
  pose (PU':=conversion_certificate PU PAnn q WQ).
  assert (MC : certificate_mass (raw PU')<=cast_cap R M).
  { pose proof (typed_subject_mass _ _ _ _ PU) as NU;
      pose proof (typed_subject_mass _ _ _ _ PA) as NA;
      pose proof (typed_subject_mass _ _ _ _ PAnn) as NAnn.
    unfold PU',cast_cap;cbn [conversion_certificate raw certificate_mass];
      clear - NU NA NAnn MU MF MP HMF HMP MQ;lia. }
  assert (RC : certificate_rank (raw PU')<=R).
  { pose proof (packet_subject_rank _ _ _ _ PU) as NU;
      pose proof (packet_subject_rank _ _ _ _ PA) as NA;
      pose proof (packet_subject_rank _ _ _ _ PAnn) as NAnn.
    unfold PU'.
    cbn [conversion_certificate raw certificate_rank maximum fold_right].
    clear - NU NA NAnn RF RU RP HRF HRP RQ.
    split_rank_caps;repeat apply Nat.max_lub;lia. }
  exists a,C,PAnn,PBody,PU';split;[clear - ES HS;lia|split;[exact EF|split;
    [clear - HMF MF;lia|split;[clear - HMF MF;lia|split]]]].
  - unfold cast_run;rewrite EQ;reflexivity.
  - split;[exact MC|split;[exact RC|split]].
    + pose proof (certificate_code_cap n (raw PU') R (n+cast_cap R M) RC (ltac:(clear - MC;lia))) as HC.
      eapply Nat.le_trans;[exact HC|apply Nat.mul_le_mono;[clear;lia|exact MC]].
    + unfold cast_run;cbn [snd];clear - CQ;lia.
Qed.
End NormalizedGradeQueries.
Print Assumptions NormalizedGradeQueries.selected_grade.
Print Assumptions NormalizedGradeQueries.application_grade.
Print Assumptions NormalizedGradeQueries.span_compare.
Print Assumptions NormalizedGradeQueries.lambda_inputs.
