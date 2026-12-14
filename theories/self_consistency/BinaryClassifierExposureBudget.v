(** A spine occurring literally in the binary subject has at most one
    application per source node, including below binders. This pays for a
    rank-dependent allowance at each of those applications. Between arguments
    the classifier can undergo any number of weak-head reductions. The
    actual packet at the start of each block bounds those reductions. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  CertificateMass CertificatePackets CertificateSpanPackets CertificateCacheCorrectness
  CertificateHereditaryCache CertificateStructureMass CertificateStructureRanks
  CertificateRankBounds
  PositiveNormalizationReductionProfile ExplicitRuleCodes ExplicitProofChecker
  ExplicitCompressedCompiler ExplicitCompressedSize ExplicitTranslationExecution ProofBinaryCodec
  OriginalNeutralClassifierSpine ScopedTermZipper
  OriginalMemoryWorkerProfile OriginalClassifierExposureInitialization AlternatingClassifierExposure
  PositiveNormalizationCertificates PositiveNormalizationCertificateHeight.

Module BinaryClassifierExposureBudget.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificatePackets.CertificatePackets CertificateSpanPackets.CertificateSpanPackets
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateHereditaryCache.CertificateHereditaryCache
  CertificateStructureMass.CertificateStructureMass CertificateStructureRanks.CertificateStructureRanks
  CertificateRankBounds.CertificateRankBounds
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  ScopedTermZipper.ScopedTermZipper OriginalNeutralClassifierSpine.OriginalNeutralClassifierSpine
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationCertificateHeight.PositiveNormalizationCertificateHeight
  OriginalMemoryWorkerProfile.OriginalMemoryWorkerProfile
  OriginalClassifierExposureInitialization.OriginalClassifierExposureInitialization
  AlternatingClassifierExposure.AlternatingClassifierExposure.

Lemma plug_nodes n m (z : zipper n m) : forall t, nodes t <= nodes (plug z t).
Proof.
  induction z; intro s; cbn [plug]; [lia| | | | | |].
  all: eapply Nat.le_trans; [|apply IHz]; cbn [nodes]; lia.
Qed.

Lemma node_spine n m (z : zipper n m) (f : Term nat n) us :
  length us + nodes f <= nodes (plug z (apply_spine f us)).
Proof. eapply Nat.le_trans; [apply spine_length|apply plug_nodes]. Qed.

Section Binary.
Variables (p : nat) (c : code) (HC : ExplicitProofChecker.ExplicitProofChecker.check c=true).
Variables (n : nat) (G : Ctx nat n) (t A : Term nat n).
Variable EQ : ExplicitProofChecker.ExplicitProofChecker.claim c =
  ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment G t A).
Variable HD : ProofBinaryCodec.decode p=Some c.
Let L := ProofBinaryCodec.bitlength p.
Let q := ExplicitTranslationExecution.output c HC n G t A EQ.

Theorem source_nodes : context_mass G + nodes t + nodes A < L.
Proof.
  pose proof (ExplicitTranslationExecution.source_size c HC n G t A EQ) as HS.
  pose proof (ExplicitCompressedCompiler.ExplicitCompressedCompiler.typing_fields _ _ _ _
    (ExplicitTranslationExecution.source c HC n G t A EQ)) as HF.
  pose proof (proj1 (ProofBinaryCodec.decoded_size _ _ HD)); unfold L; lia.
Qed.

Theorem compressed_nodes : nodes (subject q)=nodes t /\ nodes (type q)=nodes A.
Proof.
  destruct (ExplicitTranslationExecution.output_checked c HC n G t A EQ) as [_ [HT HA]].
  unfold q; rewrite HT, HA, !ExplicitCompressedSize.ExplicitCompressedSize.relabel_nodes; auto.
Qed.

Theorem literal_length m (z : zipper m n) (f : Term nat m) us :
  let root := plug z (apply_spine f us) in
  root=t \/ root=A \/ root=subject q \/ root=type q -> length us + nodes f < L.
Proof.
  cbn zeta; intro HE; pose proof (node_spine _ _ z f us) as H.
  destruct compressed_nodes as [HT HA]. pose proof source_nodes as HF.
  destruct HE as [E|[E|[E|E]]]; rewrite E in H; lia.
Qed.
End Binary.

Fixpoint left_depth {n} (t : Term nat n) :=
  match t with app f _=>S (left_depth f) | _=>0 end.

Lemma left_depth_nodes n (t : Term nat n) : left_depth t < nodes t.
Proof. induction t; cbn [left_depth nodes]; lia. Qed.

Lemma trace_depth n (G : Ctx nat n) J M f C g T k :
  trace G J M f C g T k -> left_depth f <= left_depth g.
Proof. intro tr; induction tr; cbn [left_depth] in *; lia. Qed.

Lemma trace_append n (G : Ctx nat n) J M f C g T k :
  trace G J M f C g T k -> forall a B l, trace G J M g T a B l ->
  trace G J M f C a B (k+l).
Proof.
  intro tr; induction tr; intros a B' l tail; cbn [Nat.add]; [exact tail| |].
  - eapply head; eauto.
  - eapply argument; eauto.
Qed.

(** A block starts at an actual classifier C and ends just before the next
    spine argument. Its length comes from the source packet's root profile. *)
Lemma block_length n (G : Ctx nat n) H J M f C D k X h :
  environment_bounds G H J M -> context_rank G<=J -> M<=X -> X<=tower h 2 ->
  carries G H J f C X -> Steps k C D -> k<=tower (h+J+26) 2.
Proof.
  intros env JG MX BX [r [F [Q [EF [CF [CQ [BF [BQ [JF [JQ [MF MQ]]]]]]]]]]] steps.
  pose proof (packet_fields _ _ _ _ Q H J M X env JG JQ MQ) as fields.
  pose proof (proj1 (packet_profiles _ _ _ _ Q _ _ fields)) as HP.
  eapply Nat.le_trans; [exact (proj1 (HP k D steps))|].
  eapply field_cap_tower; [eapply Nat.le_trans; eassumption|assumption].
Qed.

Lemma succ_le_exp n : S n<=2^n.
Proof. induction n; [cbn;lia|rewrite Nat.pow_succ_r';lia]. Qed.

(** Pending reductions act on a single classifier. Consuming an argument
    resets the pending path and charges one block to the literal spine. *)
Theorem trace_blocks n (G : Ctx nat n) H J M f C g T k :
  trace G J M f C g T k -> environment_bounds G H J M ->
  context_mass G<=M -> context_rank G<=J ->
  forall C0 j X h, trace G J M f C0 f C j -> Steps j C0 C ->
    M<=X -> X<=tower h 2 -> carries G H J f C0 X ->
    carries G H J g T (tower (h + S (left_depth g - left_depth f)*(J+36)) 2).
Proof.
  intros tr env MG JG. pose proof (valid _ _ _ _ env) as VH.
  induction tr as [f C|f C D g T k w EW tr IH|
                   f A B u g T k U CU BU JU MU tr IH];
    intros C0 j X h pending steps MX BX start.
  - pose proof (block_length _ _ _ _ _ _ _ _ _ _ _ env JG MX BX start steps) as Hlen.
    rewrite Nat.sub_diag. eapply enlarge with (X:=tower (h+J+26+9) 2); [|apply tower_height_monotone; lia].
    eapply (bounded _ _ _ _ _ _ _ _ _ _ X (h+J+26)); try eassumption.
    eapply Nat.le_trans; [exact BX|apply tower_height_monotone; lia].
  - apply (IH C0 (j+1) X h); try assumption.
    + eapply trace_append; [exact pending|eapply head; [exact EW|apply done]].
    + eapply steps_append; [exact steps|]. eapply steps_step;
        [eapply witness_target_step; exact EW|apply steps_zero].
  - pose proof (block_length _ _ _ _ _ _ _ _ _ _ _ env JG MX BX start steps) as Hlen.
    assert (block : trace G J M f C0 (app f u) (subst B u) (j+1)).
    { eapply trace_append; [exact pending|]. eapply argument with (U:=U); eauto using done. }
    assert (Jlen : j+1<=tower (S (h+J+26)) 2).
    { cbn [tower]. eapply Nat.le_trans; [|apply succ_le_exp]; lia. }
    assert (Y : carries G H J (app f u) (subst B u) (tower (h+J+36) 2)).
    { replace (h+J+36) with (S(h+J+26)+9) by lia.
      eapply (bounded _ _ _ _ _ _ _ _ _ _ X (S(h+J+26))); try eassumption.
      eapply Nat.le_trans; [exact BX|apply tower_height_monotone; lia]. }
    assert (MY : M<=tower (h+J+36) 2).
    { eapply Nat.le_trans; [exact MX|]. eapply Nat.le_trans; [exact BX|apply tower_height_monotone; lia]. }
    pose proof (IH _ 0 _ (h+J+36) (done _ _ _ _ _) (steps_zero _) MY (Nat.le_refl _) Y) as rest.
    pose proof (trace_depth _ _ _ _ _ _ _ _ _ tr) as depth.
    cbn [left_depth] in depth, rest. eapply enlarge; [exact rest|]. apply tower_height_monotone.
    replace (left_depth g-left_depth f) with (S(left_depth g-S(left_depth f))) by lia. nia.
Qed.

Theorem literal_trace p c HC n G t A EQ (HD : ProofBinaryCodec.decode p=Some c)
    m (z : zipper m n) (D : Ctx nat m) H J M f C g T k X h :
  let q:=ExplicitTranslationExecution.output c HC n G t A EQ in
  let L:=ProofBinaryCodec.bitlength p in
  let root:=plug z g in
  (root=t \/ root=A \/ root=subject q \/ root=type q) ->
  trace D J M f C g T k -> environment_bounds D H J M ->
  context_mass D<=M -> context_rank D<=J -> J<=L+4 ->
  M<=X -> X<=tower h 2 -> carries D H J f C X ->
  carries D H J g T (tower (h+L*(L+40)) 2).
Proof.
  cbn zeta; intros occurrence tr env MG JG JL MX BX start.
  pose proof (trace_blocks _ _ H _ _ _ _ _ _ _ tr env MG JG _ 0 _ h
    (done _ _ _ _ _) (steps_zero _) MX BX start) as run.
  pose proof (literal_length _ _ _ _ _ _ _ _ HD _ z g nil occurrence) as Lg.
  cbn [length] in Lg. pose proof (left_depth_nodes _ g) as Dg.
  eapply enlarge; [exact run|]; apply tower_height_monotone.
  apply Nat.add_le_mono_l, Nat.mul_le_mono; lia.
Qed.

End BinaryClassifierExposureBudget.
Print Assumptions BinaryClassifierExposureBudget.literal_length.
Print Assumptions BinaryClassifierExposureBudget.block_length.
Print Assumptions BinaryClassifierExposureBudget.trace_blocks.
Print Assumptions BinaryClassifierExposureBudget.literal_trace.
