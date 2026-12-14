(** Actual successive skeleton transport, with the previous fixed-rank and
    power-iteration bounds on the SAME computed outputs. The trace's endpoint
    checks remain those of the original parallel instruction program. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateMass CertificateClassifierBounds CertificateSpanBudget CertificateSpanPackets
  CertificateHereditaryCache CertificateCacheCorrectness CertificateParallelTraces
  CertificateParallelResource CertificateStructureMass CertificateStructurePackets
  CertificateStructureRanks CertificateStructureResource CertificateStructurePaths
  CertificateRankedParallel PositiveNormalizationReductionProfile CertificateRankBounds
  CertificateTypingSkeleton CertificateSkeletonTransport CertificateSkeletonEquivalence.

Module CertificateSkeletonPaths.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificateClassifierBounds.CertificateClassifierBounds
  CertificateSpanBudget.CertificateSpanBudget CertificateSpanPackets.CertificateSpanPackets
  CertificateHereditaryCache.CertificateHereditaryCache CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateParallelTraces.CertificateParallelTraces CertificateParallelResource.CertificateParallelResource
  CertificateStructureMass.CertificateStructureMass CertificateStructurePackets.CertificateStructurePackets
  CertificateStructureRanks.CertificateStructureRanks CertificateStructureResource.CertificateStructureResource
  CertificateStructurePaths.CertificateStructurePaths PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  CertificateRankBounds.CertificateRankBounds CertificateTypingSkeleton.CertificateTypingSkeleton
  CertificateSkeletonTransport.CertificateSkeletonTransport CertificateSkeletonEquivalence.CertificateSkeletonEquivalence.

Fixpoint follow {n} (ss : list (instruction n)) (G : Ctx nat n) (p : Certificate n) : option (Certificate n) :=
  match ss with
  | Datatypes.nil=>Some (strip p)
  | Datatypes.cons s ss=>match visit s G p with Some q=>follow ss G q|None=>None end
  end.

Lemma follow_strip n (ss : list (instruction n)) G p : follow ss G (strip p)=follow ss G p.
Proof. destruct ss; cbn [follow]; rewrite ?strip_idempotent,?visit_strip; reflexivity. Qed.

Theorem instruction_bound n (s : instruction n) G T (P : CertificateFor G (source s) T) H R M K J :
  valid_environment G H -> cached (raw P) -> budget P R ->
  structure_mass (raw P)<=M -> context_mass G<=M -> nodes (source s)<=K -> 2^K+64<=M ->
  context_rank G<=J -> transport_rank (raw P)<=J ->
  exists Q : CertificateFor G (target s) T,
    visit s G (raw P)=Some (strip (raw Q)) /\ transport_rank (raw Q)<=J /\
    cached (raw Q) /\ budget Q (4*weight s*(R+1)) /\ structure_mass (raw Q)<=M^(exponent K).
Proof.
  intros HH HC HR HM HG HN HK JG JP.
  pose proof (typed_subject_mass _ _ _ _ P) as HP.
  pose proof (height_structure _ (raw P)) as HD.
  destruct (CertificateRankedParallel.instruction_cached_exact _ s G T P H R (3*M) M K J
    HH HC HR ltac:(lia) HN ltac:(lia) JG JP) as [Q [EQ [JQ [CQ [RQ [DQ MQ]]]]]].
  pose proof (instruction_weight _ s) as HW.
  exists Q; split; [exact EQ|split; [exact JQ|split; [exact CQ|split; [exact RQ|]]]].
  eapply Nat.le_trans; [exact MQ|].
  eapply Nat.le_trans with (m:=mass_envelope (2*K) (coefficient (3*M) K)).
  - apply envelope_mono; lia.
  - pose proof (advance_bound M K HK); lia.
Qed.

Lemma profile_parallel n (s : instruction n) B K : Profile (source s) B K -> Profile (target s) B K.
Proof.
  intro HP; destruct (rtc_steps _ _ _ (Confluence.par_step_rtc_step _ _ (instruction_sound _ s))) as [l HL].
  eapply profile_mono; [|apply Nat.le_refl|exact (profile_reduct _ _ _ _ _ _ HP HL)]; lia.
Qed.

Theorem follow_bounded n (ss : list (instruction n)) : forall t u G T
  (P : CertificateFor G t T) H R M K B J,
  run ss t=Some u -> valid_environment G H -> cached (raw P) -> budget P R ->
  structure_mass (raw P)<=M -> context_mass G<=M -> Profile t B K -> 2^K+64<=M ->
  context_rank G<=J -> transport_rank (raw P)<=J ->
  exists R' (Q : CertificateFor G u T),
    follow ss G (raw P)=Some (strip (raw Q)) /\ transport_rank (raw Q)<=J /\
    cached (raw Q) /\ budget Q R' /\ structure_mass (raw Q)<=path_mass K (length ss) M.
Proof.
  induction ss as [|s ss IH]; intros t u G T P H R M K B J E HH HC HR HM HG HP HK JG JP.
  - cbn [run] in E; injection E as <-; exists R,P.
    split; [reflexivity|split; [exact JP|split; [exact HC|split; [exact HR|]]]].
    unfold path_mass; cbn [length Nat.pow]; lia.
  - cbn [run] in E; destruct (term_eqb t (source s)) eqn:ES; [|discriminate].
    apply term_eqb_correct in ES; subst t.
    destruct (instruction_bound _ s G T P H R M K J HH HC HR HM HG
      (profile_nodes _ _ _ _ HP) HK JG JP) as [Q [EQ [JQ [CQ [RQ MQ]]]]].
    pose proof (mass_increases K M ltac:(lia)) as Hinc.
    destruct (IH _ _ G T Q H (4*weight s*(R+1)) (M^(exponent K)) K B J E
      HH CQ RQ MQ ltac:(lia) (profile_parallel _ s B K HP) ltac:(lia) JG JQ)
      as [R' [U [EU [JU [CU [RU MU]]]]]].
    exists R',U; split.
    + cbn [follow]; rewrite EQ,follow_strip,EU; reflexivity.
    + split; [exact JU|split; [exact CU|split; [exact RU|]]].
      unfold path_mass in *; rewrite <-Nat.pow_mul_r in MU; cbn [length Nat.pow]; exact MU.
Qed.

End CertificateSkeletonPaths.
Print Assumptions CertificateSkeletonPaths.instruction_bound.
Print Assumptions CertificateSkeletonPaths.follow_bounded.
