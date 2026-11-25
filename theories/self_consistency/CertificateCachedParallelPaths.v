(** Finite parallel paths on cached original certificates. The recurrence is
    explicit; no original-source tower comparison is asserted for its iteration. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateMass CertificatePacketMass CertificateClassifierBounds CertificateSpanPackets
  CertificateConversionBounds CertificateParallelTraces CertificateParallelSpans
  CertificateHereditaryCache CertificateCacheCorrectness CertificateParallelResource
  CertificateCachedParallel CertificateBoundedUniqueness ExplicitCompilerGradeCoherence.

Module CertificateCachedParallelPaths.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificatePacketMass.CertificatePacketMass
  CertificateClassifierBounds.CertificateClassifierBounds CertificateSpanPackets.CertificateSpanPackets
  CertificateConversionBounds.CertificateConversionBounds CertificateParallelTraces.CertificateParallelTraces
  CertificateParallelSpans.CertificateParallelSpans CertificateHereditaryCache.CertificateHereditaryCache
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateParallelResource.CertificateParallelResource
  CertificateCachedParallel.CertificateCachedParallel.

Record Limits := {
  support_limit : nat;
  depth_limit : nat;
  mass_limit : nat
}.

Definition advance L := {|
  support_limit := 8*mass_limit L*(support_limit L+1);
  depth_limit := 8*mass_limit L*(depth_limit L+2);
  mass_limit := mass_envelope (2*mass_limit L)
    (coefficient (support_limit L) (3*mass_limit L))+mass_limit L
|}.
Fixpoint after k L := match k with 0 => L | S k => after k (advance L) end.

Definition bounded_packet {n G t T} (P : @CertificateFor n G t T) L :=
  cached (raw P) /\ budget P (support_limit L) /\
  height (raw P) <= depth_limit L /\ certificate_mass (raw P) <= mass_limit L.

Lemma mass_advance L : mass_limit L <= mass_limit (advance L).
Proof. cbn [advance mass_limit]; lia. Qed.
Lemma mass_after k L : mass_limit L <= mass_limit (after k L).
Proof.
  revert L; induction k; intro L; cbn [after]; [lia |].
  eapply Nat.le_trans; [apply mass_advance | apply IHk].
Qed.

Theorem parallel_cached n (t u : Term nat n) : par_step nat n t u ->
  forall G T (P : CertificateFor G t T) H L,
  valid_environment G H -> bounded_packet P L -> context_mass G <= mass_limit L ->
  exists Q : CertificateFor G u T, bounded_packet Q (advance L).
Proof.
  intros Hstep G T P H L HH [HC [HR [HD HM]]] HG.
  destruct (instruction_complete _ _ _ Hstep) as [s [ES ET]].
  subst t u.
  pose proof (typed_subject_mass _ _ _ _ P) as HN.
  destruct (instruction_cached _ s G T P H (support_limit L) (3*mass_limit L)
    (depth_limit L) HH HC HR ltac:(lia) HD)
    as [Q [HQ [HS [HDQ HMQ]]]].
  pose proof (instruction_weight _ s) as HW.
  exists Q; split; [exact HQ | split].
  - eapply budget_mono; [exact HS | cbn [advance support_limit]; nia].
  - split.
    + cbn [advance depth_limit]; nia.
    + eapply Nat.le_trans; [exact HMQ |].
      eapply Nat.le_trans with (m:=mass_envelope (2*mass_limit L)
        (coefficient (support_limit L) (3*mass_limit L)));
        [apply envelope_mono; lia | cbn [advance mass_limit]; lia].
Qed.

Theorem path_cached n k (t u : Term nat n) : path k t u ->
  forall G T (P : CertificateFor G t T) H L,
  valid_environment G H -> bounded_packet P L -> context_mass G <= mass_limit L ->
  exists Q : CertificateFor G u T, bounded_packet Q (after k L).
Proof.
  intro Hp; induction Hp; intros G T P J L HJ HP HG.
  - exists P; exact HP.
  - destruct (parallel_cached _ _ _ H G T P J L HJ HP HG) as [Q HQ].
    apply IHHp with (P:=Q) (H:=J); [exact HJ | exact HQ |].
    eapply Nat.le_trans; [exact HG | apply mass_advance].
Qed.

Theorem span_common_packets n k G t u A B
  (P : @CertificateFor n G t A) (Q : CertificateFor G u B) H L :
  span k t u -> valid_environment G H -> bounded_packet P L -> bounded_packet Q L ->
  context_mass G <= mass_limit L ->
  exists v (PV : CertificateFor G v A) (QV : CertificateFor G v B),
    bounded_packet PV (after k L) /\ bounded_packet QV (after k L).
Proof.
  intros [v [HT HU]] HH HP HQ HG.
  destruct (path_cached _ _ _ _ HT _ _ P H L HH HP HG) as [PV HPV].
  destruct (path_cached _ _ _ _ HU _ _ Q H L HH HQ HG) as [QV HQV].
  exists v,PV,QV; auto.
Qed.

Theorem type_comparison n k G t u A B
  (P : @CertificateFor n G t A) (Q : CertificateFor G u B) H L :
  span k t u -> valid_environment G H -> bounded_packet P L -> bounded_packet Q L ->
  context_mass G <= mass_limit L -> span (2*support_limit (after k L)) A B.
Proof.
  intros HS HH HP HQ HG.
  destruct (span_common_packets _ _ _ _ _ _ _ P Q H L HS HH HP HQ HG)
    as [v [PV [QV [[CP [RP [DP MP]]] [CQ [RQ [DQ MQ]]]]]]].
  replace (2*support_limit (after k L)) with
    (support_limit (after k L)+support_limit (after k L)) by lia.
  exact (ExplicitCompilerGradeCoherence.ExplicitCompilerGradeCoherence.packet_type_comparison
    _ _ _ _ _ PV QV _ _ RP RQ).
Qed.

Corollary classifier_grade n k G t u a b
  (P : @CertificateFor n G t (𝓤 a)) (Q : CertificateFor G u (𝓤 b)) H L :
  span k t u -> valid_environment G H -> bounded_packet P L -> bounded_packet Q L ->
  context_mass G <= mass_limit L -> a = b.
Proof.
  intros HS HH HP HQ HG.
  apply CertificateBoundedUniqueness.CertificateBoundedUniqueness.span_sort_rigid
    with (k:=2*support_limit (after k L)) (n:=n).
  eapply type_comparison; eassumption.
Qed.

End CertificateCachedParallelPaths.
Print Assumptions CertificateCachedParallelPaths.parallel_cached.
Print Assumptions CertificateCachedParallelPaths.path_cached.
Print Assumptions CertificateCachedParallelPaths.span_common_packets.
Print Assumptions CertificateCachedParallelPaths.type_comparison.
Print Assumptions CertificateCachedParallelPaths.classifier_grade.
