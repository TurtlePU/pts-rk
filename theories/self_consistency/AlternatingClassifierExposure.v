(** One bound for alternating weak head reductions and genuine dependent
    applications. A trace supplies only the syntactic steps and the original
    checked arguments. Both the visible typing and its exact classifier
    are reconstructed throughout. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Confluence.
From PTSrk.NormalizationComplexity Require Import Rank Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets CertificateMass
  CertificateEqualityOperations CertificateClassifierErasure CertificateHereditaryCache
  CertificateCacheCorrectness CertificateSpanPackets CertificateSpanBudget CertificateParallelSpans
  CertificateConversionBounds CertificateStructureMass CertificateStructurePackets
  CertificateRankBounds CertificateStructureRanks CertificateSpanRanks
  PositiveNormalizationCertificates PositiveNormalizationCertificateHeight
  CertificateCachedWeakReduction WeakClassifierExposure OriginalClassifierExposure ElementaryTowerEnvelopes.

Module AlternatingClassifierExposure.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificateEqualityOperations.CertificateEqualityOperations
  CertificateClassifierErasure.CertificateClassifierErasure CertificateHereditaryCache.CertificateHereditaryCache
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateSpanPackets.CertificateSpanPackets
  CertificateSpanBudget.CertificateSpanBudget CertificateParallelSpans.CertificateParallelSpans
  CertificateConversionBounds.CertificateConversionBounds CertificateStructureMass.CertificateStructureMass
  CertificateStructurePackets.CertificateStructurePackets CertificateRankBounds.CertificateRankBounds
  CertificateStructureRanks.CertificateStructureRanks PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Section Trace.
Context {n} (G:Ctx nat n).
Variable H : Fin n -> result n.
Variable J M : nat.

Inductive trace : Term nat n -> Term nat n -> Term nat n -> Term nat n -> nat -> Prop :=
| done f C : trace f C f C 0
| head f C D g T k w : witness_target C w=Some D -> trace f D g T k -> trace f C g T (S k)
| argument f A B u g T k (U:CertificateFor G u A) :
  cached (raw U) -> budget U M -> transport_rank (raw U)<=J -> structure_mass (raw U)<=M ->
  trace (app f u) (B ◁ u) g T k -> trace f (Π A B) g T (S k).

Definition carries f C X := exists r (F:CertificateFor G f C) (P:CertificateFor G C (𝓤 r)),
  execute (raw F) G H=(r,raw P) /\ core (raw F) /\ cached (raw P) /\
  budget F X /\ budget P X /\ transport_rank (raw F)<=J /\ transport_rank (raw P)<=J /\
  structure_mass (raw F)<=X /\ structure_mass (raw P)<=X.

Lemma enlarge f C X Y : carries f C X -> X<=Y -> carries f C Y.
Proof.
  intros [r [F [P [EX [CF [CP [BF [BP [JF [JP [MF MP]]]]]]]]]]] LE.
  exists r,F,P;repeat split;try assumption;try lia; eapply budget_mono;eassumption.
Qed.

Definition advance X := X*WeakClassifierExposure.scale X + OriginalClassifierExposure.entry_mass X X +
  32*(X+1)^3+256.
Lemma increasing X : X<=advance X.
Proof. unfold advance;cbn [Nat.pow];nia. Qed.

Lemma reduce f C D w X : witness_target C w=Some D -> carries f C X ->
  valid_environment G H -> context_mass G<=X -> context_rank G<=J -> carries f D (advance X).
Proof.
  intros EW [r [F [P [EX [CF [CP [BF [BP [JF [JP [MF MP]]]]]]]]]]] VH MG JG.
  destruct (WeakClassifierExposure.step w _ _ _ EW _ _ P H X J X VH CP BP MP MG JG JP)
    as [Q [CQ [BQ [JQ MQ]]]].
  assert (edge:path 1 C D).
  { eapply path_next; [apply Confluence.step_par_step;exact (PositiveNormalizationCertificateHeight.witness_target_step w _ _ _ EW)|constructor]. }
  pose proof (packet_subject_rank _ _ _ _ P) as JC.
  destruct (CertificateSpanRanks.path_witness _ _ _ _ J edge ltac:(lia)) as [e [EE JE]].
  pose (F':=conversion_certificate F Q e EE).
  exists r,F',Q;split;[reflexivity|]. split;[exact CF|]. split;[exact CQ|].
  assert (room:3*X+1<=advance X) by (unfold advance;cbn [Nat.pow];nia).
  split;[unfold F'; eapply budget_mono;[apply conversion_budget with (k:=1);[exact BF|exact BQ|exists D;split;[exact edge|apply path_reflexive]]|lia]|].
  split;[eapply budget_mono;[exact BQ|lia]|].
  split;[apply conversion_rank; assumption|]. split;[exact JQ|].
  pose proof (typed_subject_mass _ _ _ _ F) as NF.
  pose proof (typed_subject_mass _ _ _ _ P) as NC.
  pose proof (CertificateCachedWeakReduction.weak_target_nodes w _ _ _ EW) as ND.
  assert (HQ:structure_mass (raw Q)<=X*WeakClassifierExposure.scale X)
    by (eapply Nat.le_trans;[exact MQ|apply Nat.mul_le_mono_r,MP]).
  assert (ND':nodes D<=X^2) by (eapply Nat.le_trans;[exact ND|apply Nat.pow_le_mono_l;lia]).
  assert (overhead:1+nodes f+nodes C+nodes D+structure_mass (raw F)<=32*(X+1)^3)
    by (cbn [Nat.pow] in ND' |- *;nia).
  split; unfold advance;cbn [F' conversion_certificate raw structure_mass]; lia.
Qed.

Lemma consume f A B u (U:CertificateFor G u A) X :
  cached (raw U) -> budget U M -> transport_rank (raw U)<=J -> structure_mass (raw U)<=M ->
  carries f (Π A B) X -> M<=X -> context_mass G<=M -> context_rank G<=J ->
  carries (app f u) (B ◁ u) (advance X).
Proof.
  intros CU BU JU MU [r [F [P [EX [CF [CP [BF [BP [JF [JP [MF MP]]]]]]]]]]] MX MG JG.
  destruct (OriginalClassifierExposure.reenter _ _ _ _ _ _ H X M X X J P U
    (cached_core _ _ CP) BP JP MP (cached_core _ _ CU) BU JU ltac:(lia) JG ltac:(lia))
    as [a [b [PA [PB [_ [_ [_ [_ [_ [_ [_ [_ [exec [CQ [BQ [JQ MQ]]]]]]]]]]]]]]]].
  assert (reflTy:witnessed (Refl (Π A B)) (Π A B) (Π A B)) by (repeat split;reflexivity).
  pose (F':=conversion_certificate F P (Refl (Π A B)) reflTy).
  exists b,(application_certificate F' U),(substitution_certificate PB U).
  split;[apply exec|]. split;[exact (conj CF CU)|]. split;[exact CQ|].
  assert (room:X+M<=advance X) by (unfold advance;cbn [Nat.pow];nia).
  assert (Bf:budget F' X).
  { unfold F';eapply budget_mono;[apply conversion_budget with (k:=0);[exact BF|exact BP|apply span_reflexive]|lia]. }
  split;[eapply budget_mono;[apply application_budget;[exact Bf|exact BU]|lia]|].
  split;[eapply budget_mono;[exact BQ|lia]|].
  pose proof (packet_subject_rank _ _ _ _ P) as JC.
  split;[apply application_rank;[unfold F'; apply conversion_rank;[exact JF|exact JP|cbn [equality_rank];lia]|exact JU]|].
  split;[exact JQ|].
  pose proof (typed_subject_mass _ _ _ _ F) as NF. pose proof (typed_subject_mass _ _ _ _ P) as NP.
  pose proof (typed_subject_mass _ _ _ _ U) as NU. cbn [nodes] in NP.
  assert (extra:8+2*nodes f+nodes u+3*(nodes A+nodes B)+structure_mass (raw F)+
    structure_mass (raw P)+structure_mass (raw U)<=32*(X+1)^3) by (cbn [Nat.pow];nia).
  split.
  - eapply Nat.le_trans with (m:=32*(X+1)^3);[|unfold advance;lia].
    eapply Nat.le_trans;[|exact extra]. cbn [F' conversion_certificate application_certificate raw structure_mass nodes];lia.
  - eapply Nat.le_trans;[exact MQ|unfold advance;lia].
Qed.

Fixpoint iterate X k := match k with 0=>X | S j=>iterate (advance X) j end.

Theorem run f C g T k : trace f C g T k -> forall X,
  valid_environment G H -> context_mass G<=M -> context_rank G<=J -> M<=X ->
  carries f C X -> carries g T (iterate X k).
Proof.
  intro path; induction path; intros X VH MG JG MX start; cbn [iterate]; [exact start| |].
  - apply IHpath; [assumption|assumption|assumption|eapply Nat.le_trans;[exact MX|apply increasing]|].
    eapply reduce; eauto; lia.
  - apply IHpath; [assumption|assumption|assumption|eapply Nat.le_trans;[exact MX|apply increasing]|].
    apply (consume _ _ _ _ U); assumption.
Qed.
End Trace.

Lemma polynomial X : advance X+256<=(X+256)^9.
Proof. unfold advance,WeakClassifierExposure.scale,WeakClassifierExposure.field_cap,OriginalClassifierExposure.entry_mass.
  cbn [Nat.pow]; nia. Qed.

Lemma iterate_bound k : forall X, iterate X k+256 <= (X+256)^(9^k).
Proof.
 induction k;intro X;cbn [iterate];[cbn [Nat.pow];lia|].
 eapply Nat.le_trans;[apply IHk|]. eapply Nat.le_trans;[apply Nat.pow_le_mono_l,polynomial|].
 rewrite <-Nat.pow_mul_r;cbn [Nat.pow];apply Nat.le_refl.
Qed.
Lemma uniform_height h X k : X<=tower h 2 -> k<=tower h 2 ->
  iterate X k<=tower (h+9) 2.
Proof.
  intros HX HK. pose (e:=ElementaryTowerEnvelopes.Power
    (ElementaryTowerEnvelopes.Sum (ElementaryTowerEnvelopes.Input 0) (ElementaryTowerEnvelopes.Constant 256))
    (ElementaryTowerEnvelopes.Power (ElementaryTowerEnvelopes.Constant 9) (ElementaryTowerEnvelopes.Input 1))).
  pose (v i := match i with 0=>X|_=>k end).
  assert (inputs:forall i,v i<=tower h 256).
  { intro i; eapply Nat.le_trans with (m:=tower h 2);[destruct i; assumption|apply tower_monotone;lia]. }
  pose proof (ElementaryTowerEnvelopes.expression_bound e h 256 v inputs ltac:(unfold e;reflexivity)) as BE.
  change ((X+256)^(9^k)<=tower (h+6) 258) in BE.
  eapply Nat.le_trans;[apply Nat.le_trans with (m:=iterate X k+256);[lia|apply iterate_bound]|].
  eapply Nat.le_trans;[exact BE|].
  replace (h+9) with ((h+6)+3) by lia; rewrite (tower_composition (h+6) 3 2).
  apply tower_monotone.
  change (258<=2^16);eapply Nat.le_trans with (m:=2^9);[change (258<=512);lia|apply Nat.pow_le_mono_r;lia].
Qed.

Theorem bounded n (G:Ctx nat n) H J M f C g T k X h :
  trace G J M f C g T k -> valid_environment G H -> context_mass G<=M -> context_rank G<=J ->
  M<=X -> carries G H J f C X -> X<=tower h 2 -> k<=tower h 2 ->
  carries G H J g T (tower (h+9) 2).
Proof. intros tr VH MG JG MX start BX BK. eapply enlarge; [apply (run G H J M _ _ _ _ _ tr X);assumption|apply uniform_height;assumption]. Qed.
End AlternatingClassifierExposure.
Print Assumptions AlternatingClassifierExposure.reduce.
Print Assumptions AlternatingClassifierExposure.consume.
Print Assumptions AlternatingClassifierExposure.run.
Print Assumptions AlternatingClassifierExposure.bounded.
