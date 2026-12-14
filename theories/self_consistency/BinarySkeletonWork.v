(** Original binary length bounds the COMPLETE actual skeleton trace work.
    The raw work theorem is independent of typing. Its accepted-source
    specialization uses the existing native profile, not an internal EA axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass CertificateStructureMass
  CertificateParallelTraces CertificateSkeletonPaths CertificateSkeletonTraceWork
  CertificateSkeletonWorkEnvelope CertificateSkeletonWorkPower PositiveNormalizationReductionProfile
  ExplicitCompilerCache ExplicitCompilerPayloadCache ProofBinaryCodec BinaryTransportBounds
  ElementaryTowerEnvelopes SourceReadbackWitnesses PositiveNormalizationSuppliedTower.

Module BinarySkeletonWork.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass CertificateStructureMass.CertificateStructureMass
  CertificateParallelTraces.CertificateParallelTraces CertificateSkeletonTraceWork.CertificateSkeletonTraceWork
  CertificateSkeletonWorkEnvelope.CertificateSkeletonWorkEnvelope CertificateSkeletonWorkPower.CertificateSkeletonWorkPower
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  ExplicitCompilerCache.ExplicitCompilerCache ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Definition trace_bound L := (BinaryTransportBounds.initial_mass L+128)^
  (28^(1+(2*BinaryTransportBounds.source_profile L+2)*BinaryTransportBounds.source_profile L)).

Lemma profile_sources n (ss : list (instruction n)) : forall t u H K,
  Profile t H K -> run ss t=Some u -> sources_bounded ss K.
Proof.
  induction ss as [|s ss IH]; intros t u H K HP E; cbn [sources_bounded]; [exact I|].
  cbn [run] in E; destruct (term_eqb t (source s)) eqn:ES; [|discriminate].
  apply term_eqb_correct in ES; subst t; split; [exact (profile_nodes _ _ _ _ HP)|].
  apply IH with (t:=target s) (u:=u) (H:=H); [apply CertificateSkeletonPaths.profile_parallel,HP|exact E].
Qed.

Theorem binary_follow_work c HC t A E p ss u : ProofBinaryCodec.decode p=Some c ->
  run ss (subject (ready_translation c HC t A E))=Some u ->
  length ss<=BinaryTransportBounds.source_profile (ProofBinaryCodec.bitlength p) ->
  snd (follow_run ss ε (ready_translation c HC t A E))<=trace_bound (ProofBinaryCodec.bitlength p).
Proof.
  intros HD HE HL; set (L:=ProofBinaryCodec.bitlength p); set (q:=ready_translation c HC t A E).
  pose proof (BinaryTransportBounds.binary_profile c HC t A E p HD) as HP.
  pose proof (profile_sources _ ss _ _ _ _ HP HE) as HS.
  pose proof (binary_ready_mass p c HC t A E HD) as HM; fold q L in HM.
  change (certificate_mass q<=BinaryTransportBounds.cache_mass L) in HM.
  fold L in HS,HL; pose proof (full_mass _ q) as HQ.
  destruct (follow_bound _ ss ε q (BinaryTransportBounds.initial_mass L) (BinaryTransportBounds.source_profile L)
    ltac:(unfold BinaryTransportBounds.initial_mass;lia) ltac:(cbn [context_mass];lia)
    ltac:(unfold BinaryTransportBounds.initial_mass;lia) HS) as [HW Hout].
  pose proof (CertificateSkeletonWorkPower.envelope_power (work_depth ss) (BinaryTransportBounds.initial_mass L)) as HB.
  pose proof (depth_bound _ ss _ HS) as HDP.
  eapply Nat.le_trans; [exact HW|].
  eapply Nat.le_trans; [|unfold trace_bound;apply Nat.pow_le_mono_r].
  - exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) HB).
  - unfold BinaryTransportBounds.initial_mass;lia.
  - apply Nat.pow_le_mono_r; [lia|nia].
Qed.

Definition trace_expression :=
  let k:=Input 0 in let m:=Input 1 in
  let init:=Sum (Sum (Power (Constant 2) k) m) (Constant 64) in
  Power (Sum init (Constant 128))
    (Power (Constant 28) (Sum (Constant 1) (Product (Sum (Product (Constant 2) k) (Constant 2)) k))).

Theorem trace_tower L : trace_bound L<=tower (3*L+28) (BinaryTransportBounds.seed L+6).
Proof.
  assert (HP : BinaryTransportBounds.source_profile L<=tower (3*L+10) (BinaryTransportBounds.seed L)).
  { unfold BinaryTransportBounds.source_profile; eapply Nat.le_trans with (m:=tower (L+5) (BinaryTransportBounds.seed L)).
    - apply tower_monotone; unfold BinaryTransportBounds.seed;cbn [Nat.pow];nia.
    - apply tower_height_monotone;lia. }
  assert (HM : BinaryTransportBounds.cache_mass L<=tower (3*L+10) (BinaryTransportBounds.seed L)).
  { unfold BinaryTransportBounds.cache_mass;apply tower_monotone;unfold BinaryTransportBounds.seed;lia. }
  pose proof (expression_bound trace_expression (3*L+10) (BinaryTransportBounds.seed L)
    (fun i=>match i with 0=>BinaryTransportBounds.source_profile L|_=>BinaryTransportBounds.cache_mass L end)
    ltac:(intros [|i];assumption) ltac:(change (128<=BinaryTransportBounds.seed L);unfold BinaryTransportBounds.seed;nia)) as H.
  change (trace_bound L<=tower (3*L+10+18) (BinaryTransportBounds.seed L+6)) in H.
  replace (3*L+28) with (3*L+10+18) by lia; exact H.
Qed.

Theorem trace_fits L : trace_bound L<=tower (PositiveNormalizationSuppliedTower.cubic_height 8 400 L) 2.
Proof.
  eapply Nat.le_trans; [apply trace_tower|].
  eapply Nat.le_trans; [apply SourceReadbackWitnesses.seed_absorption|].
  apply tower_height_monotone; unfold PositiveNormalizationSuppliedTower.cubic_height,BinaryTransportBounds.seed;
    cbn [Nat.pow];nia.
Qed.

End BinarySkeletonWork.
Print Assumptions BinarySkeletonWork.binary_follow_work.
Print Assumptions BinarySkeletonWork.trace_tower.
Print Assumptions BinarySkeletonWork.trace_fits.
