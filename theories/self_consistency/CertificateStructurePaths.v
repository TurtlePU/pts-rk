(** Composition along ACTUAL counted original reductions. The independent
    source profile bounds current term size K; expanded typing structure is
    never substituted for K. Equality-code interiors still need their own
    bound. These are native resource theorems, not EA deduction data. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Reduction Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateMass CertificateClassifierBounds CertificateSpanBudget CertificateSpanPackets
  CertificateParallelTraces CertificateHereditaryCache CertificateCacheCorrectness
  CertificateParallelResource PositiveNormalizationReductionProfile
  CertificateStructureMass CertificateStructurePackets CertificateStructureViews
  CertificateStructureResource CertificateStructureParallel ElementaryTowerEnvelopes
  CertificateStructureRanks CertificateRankedParallel CertificateRankBounds.

Module CertificateStructurePaths.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificateClassifierBounds.CertificateClassifierBounds
  CertificateSpanBudget.CertificateSpanBudget CertificateSpanPackets.CertificateSpanPackets
  CertificateParallelTraces.CertificateParallelTraces
  CertificateHereditaryCache.CertificateHereditaryCache CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateParallelResource.CertificateParallelResource
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  CertificateStructureMass.CertificateStructureMass CertificateStructurePackets.CertificateStructurePackets
  CertificateStructureViews.CertificateStructureViews CertificateStructureResource.CertificateStructureResource
  CertificateStructureRanks.CertificateStructureRanks CertificateRankBounds.CertificateRankBounds.

Lemma height_structure n (p : Certificate n) : height p<=structure_mass p.
Proof. induction p; cbn [height structure_mass]; lia. Qed.
Lemma exponent_positive K : 1<=exponent K.
Proof. unfold exponent; pose proof (power_positive 5 (2*K) ltac:(lia)); lia. Qed.
Lemma mass_increases K M : 1<=M -> M<=M^(exponent K).
Proof. intro HM; apply power_input; [exact HM|apply exponent_positive]. Qed.

Theorem one_step n (t u : Term nat n) : step nat n t u ->
  forall G T (P : CertificateFor G t T) H R M K,
  valid_environment G H -> cached (raw P) -> budget P R ->
  structure_mass (raw P)<=M -> context_mass G<=M ->
  nodes t<=K -> 2^K+64<=M ->
  exists Q : CertificateFor G u T,
    cached (raw Q) /\ budget Q (8*K*(R+1)) /\
    structure_mass (raw Q)<=M^(exponent K).
Proof.
  intros HS G T P H R M K HH HC HR HM HG HN HK.
  destruct (instruction_complete _ _ _ (Confluence.step_par_step _ _ HS)) as [s [ES ET]].
  subst t u.
  pose proof (typed_subject_mass _ _ _ _ P) as HP.
  pose proof (height_structure _ (raw P)) as HD.
  destruct (CertificateStructureParallel.instruction_cached _ s G T P H R (3*M) M K
    HH HC HR ltac:(lia) HN ltac:(lia)) as [Q [CQ [RQ [DQ MQ]]]].
  pose proof (instruction_weight _ s) as HW.
  exists Q; split; [exact CQ|split].
  - eapply budget_mono; [exact RQ|nia].
  - eapply Nat.le_trans; [exact MQ|].
    eapply Nat.le_trans with (m:=mass_envelope (2*K) (coefficient (3*M) K)).
    + apply envelope_mono; lia.
    + pose proof (advance_bound M K HK); lia.
Qed.

Definition path_mass K k M := M^((exponent K)^k).

Theorem counted_path n k (t u : Term nat n) : Steps k t u ->
  forall G T (P : CertificateFor G t T) H R M K B,
  valid_environment G H -> cached (raw P) -> budget P R ->
  structure_mass (raw P)<=M -> context_mass G<=M ->
  Profile t B K -> 2^K+64<=M ->
  exists R' (Q : CertificateFor G u T),
    cached (raw Q) /\ budget Q R' /\
    R'+1<=(8*K+1)^k*(R+1) /\ structure_mass (raw Q)<=path_mass K k M.
Proof.
  intro HS; induction HS as [t|k t v u HV HS IH];
    intros G T P H R M K B HH HC HR HM HG HP HK.
  - exists R,P; repeat split; try assumption;
      unfold path_mass; cbn [Nat.pow]; nia.
  - destruct (one_step _ _ _ HV _ _ P H R M K HH HC HR HM HG
      (profile_nodes _ _ _ _ HP) HK) as [Q [CQ [RQ MQ]]].
    pose proof (mass_increases K M ltac:(lia)) as Hinc.
    pose proof (profile_reduct _ 1 _ _ B K HP
      (steps_step 0 _ _ _ HV (steps_zero v))) as HPv.
    destruct (IH G T Q H (8*K*(R+1)) (M^(exponent K)) K (B-1)
      HH CQ RQ MQ ltac:(lia) HPv ltac:(lia)) as [R' [U [CU [RU [BU MU]]]]].
    exists R',U; split; [exact CU|split; [exact RU|split]].
    + cbn [Nat.pow]; nia.
    + unfold path_mass in *; rewrite <-Nat.pow_mul_r in MU.
      cbn [Nat.pow]; exact MU.
Qed.

Theorem ranked_one_step n (t u : Term nat n) : step nat n t u ->
  forall G T (P : CertificateFor G t T) H R M K J,
  valid_environment G H -> cached (raw P) -> budget P R ->
  structure_mass (raw P)<=M -> context_mass G<=M ->
  nodes t<=K -> 2^K+64<=M -> context_rank G<=J -> transport_rank (raw P)<=J ->
  exists Q : CertificateFor G u T,
    transport_rank (raw Q)<=J /\ cached (raw Q) /\ budget Q (8*K*(R+1)) /\
    structure_mass (raw Q)<=M^(exponent K).
Proof.
  intros HS G T P H R M K J HH HC HR HM HG HN HK JG JP.
  destruct (instruction_complete _ _ _ (Confluence.step_par_step _ _ HS)) as [s [ES ET]].
  subst t u.
  pose proof (typed_subject_mass _ _ _ _ P) as HP.
  pose proof (height_structure _ (raw P)) as HD.
  destruct (CertificateRankedParallel.instruction_cached _ s G T P H R (3*M) M K J
    HH HC HR ltac:(lia) HN ltac:(lia) JG JP) as [Q [JQ [CQ [RQ [DQ MQ]]]]].
  pose proof (instruction_weight _ s) as HW.
  exists Q; split; [exact JQ|]. split; [exact CQ|split].
  - eapply budget_mono; [exact RQ|nia].
  - eapply Nat.le_trans; [exact MQ|].
    eapply Nat.le_trans with (m:=mass_envelope (2*K) (coefficient (3*M) K)).
    + apply envelope_mono; lia.
    + pose proof (advance_bound M K HK); lia.
Qed.

Theorem ranked_counted_path n k (t u : Term nat n) : Steps k t u ->
  forall G T (P : CertificateFor G t T) H R M K B J,
  valid_environment G H -> cached (raw P) -> budget P R ->
  structure_mass (raw P)<=M -> context_mass G<=M ->
  Profile t B K -> 2^K+64<=M -> context_rank G<=J -> transport_rank (raw P)<=J ->
  exists R' (Q : CertificateFor G u T),
    transport_rank (raw Q)<=J /\ cached (raw Q) /\ budget Q R' /\
    R'+1<=(8*K+1)^k*(R+1) /\ structure_mass (raw Q)<=path_mass K k M.
Proof.
  intro HS; induction HS as [t|k t v u HV HS IH];
    intros G T P H R M K B J HH HC HR HM HG HP HK JG JP.
  - exists R,P; repeat split; try assumption;
      unfold path_mass; cbn [Nat.pow]; nia.
  - destruct (ranked_one_step _ _ _ HV _ _ P H R M K J HH HC HR HM HG
      (profile_nodes _ _ _ _ HP) HK JG JP) as [Q [JQ [CQ [RQ MQ]]]].
    pose proof (mass_increases K M ltac:(lia)) as Hinc.
    pose proof (profile_reduct _ 1 _ _ B K HP
      (steps_step 0 _ _ _ HV (steps_zero v))) as HPv.
    destruct (IH G T Q H (8*K*(R+1)) (M^(exponent K)) K (B-1) J
      HH CQ RQ MQ ltac:(lia) HPv ltac:(lia) JG JQ) as [R' [U [JU [CU [RU [BU MU]]]]]].
    exists R',U; split; [exact JU|]. split; [exact CU|split; [exact RU|split]].
    + cbn [Nat.pow]; nia.
    + unfold path_mass in *; rewrite <-Nat.pow_mul_r in MU.
      cbn [Nat.pow]; exact MU.
Qed.

Definition path_expression :=
  ElementaryTowerEnvelopes.Power (ElementaryTowerEnvelopes.Input 0)
    (ElementaryTowerEnvelopes.Power
      (ElementaryTowerEnvelopes.Product (ElementaryTowerEnvelopes.Constant 41)
        (ElementaryTowerEnvelopes.Power (ElementaryTowerEnvelopes.Constant 5)
          (ElementaryTowerEnvelopes.Product (ElementaryTowerEnvelopes.Constant 2)
            (ElementaryTowerEnvelopes.Input 1))))
      (ElementaryTowerEnvelopes.Input 2)).

Theorem path_mass_tower K k M h seed : 41<=seed ->
  K<=tower h seed -> k<=tower h seed -> M<=tower h seed ->
  path_mass K k M<=tower (h+15) (seed+5).
Proof.
  intros HC HK Hk HM.
  pose proof (ElementaryTowerEnvelopes.expression_bound path_expression h seed
    (fun i=>match i with 0=>M|1=>K|_=>k end)) as HB.
  apply HB; [intros [|[|i]]; assumption|exact HC].
Qed.

End CertificateStructurePaths.
Print Assumptions CertificateStructurePaths.one_step.
Print Assumptions CertificateStructurePaths.counted_path.
Print Assumptions CertificateStructurePaths.path_mass_tower.
Print Assumptions CertificateStructurePaths.ranked_counted_path.
