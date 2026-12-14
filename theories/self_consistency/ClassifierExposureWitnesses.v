(** Serialize both certificates at a carried classifier, including every
    equality witness. A reflexive original conversion binds the chosen
    compact classifier to the stored visible proof. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds Rank Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets CertificateMass
  CertificateMassEncoding CertificateSerialization CertificateQueryEncoding CertificateCacheCorrectness
  CertificateClassifierErasure CertificateClassifierGrades CertificateHereditaryCache CertificateRankBounds
  CertificateStructureRanks CertificateStructureMass CertificateStructurePackets CertificateRewitnessing
  CertificateBoundedRewitnessing CertificateEndpointProfiles CertificateProfileEquality
  CertificateEqualityOperations ArithmeticTreeCodes ReadbackTreeCodeEnvelope ElementaryTowerEnvelopes
  AlternatingClassifierExposure OriginalClassifierExposureInitialization.

Module ClassifierExposureWitnesses.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificateClassifierErasure.CertificateClassifierErasure
  CertificateRankBounds.CertificateRankBounds CertificateStructureRanks.CertificateStructureRanks
  CertificateStructureMass.CertificateStructureMass CertificateStructurePackets.CertificateStructurePackets
  CertificateHereditaryCache.CertificateHereditaryCache CertificateRewitnessing.CertificateRewitnessing
  CertificateBoundedRewitnessing.CertificateBoundedRewitnessing OriginalClassifierExposureInitialization.OriginalClassifierExposureInitialization
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Definition numerical {n} (p:Certificate n) := ArithmeticTreeCodes.ArithmeticTreeCodes.encode (CertificateSerialization.encode_certificate p).
Definition mass_cap J X := 4*X+2*full_cap J X+2.
Definition code_cap J X := let mass:=mass_cap J X in
  ReadbackTreeCodeEnvelope.envelope (16*(S J+X+mass+1)*mass).

Lemma small_copy n (G:Ctx nat n) H J X t A (P:CertificateFor G t A) :
  environment_bounds G H J X -> context_rank G<=J ->
  transport_rank (raw P)<=J -> structure_mass (raw P)<=X ->
  exists Q:CertificateFor G t A, same_typing _ (raw P) (raw Q) /\
    certificate_mass (raw Q)<=full_cap J X /\ certificate_rank (raw Q)<=J.
Proof.
  intros [[WG] VH GH _] JG JP MP.
  destruct (bounded_original_certificate _ (raw P) G H J X WG (proj1 (raw_checked P)) VH JG
    (Nat.le_trans _ _ _ (literal_bound _ _) JP) GH MP) as [q [same [checked [mass [rank _]]]]].
  destruct (fields _ _ _ same) as [ES ET].
  assert (matches_q:matches q t A) by (unfold matches;rewrite ES,ET;exact (proj2 (raw_checked P))).
  exists {| raw:=q;raw_checked:=conj checked matches_q |};cbn [raw];auto.
Qed.

Definition witnesses {n} (G:Ctx nat n) H f C V :=
  exists r (F:CertificateFor G f C) (P:CertificateFor G C (𝓤 r)),
    execute (raw F) G H=(r,raw P) /\ cached (raw F) /\ cached (raw P) /\
    numerical (raw F)<V /\ numerical (raw P)<V.

Theorem serialize n (G:Ctx nat n) H J M X f C :
  environment_bounds G H J M -> context_rank G<=J -> context_mass G<=X -> M<=X ->
  AlternatingClassifierExposure.carries G H J f C X -> witnesses G H f C (code_cap J X).
Proof.
  intros env JG MG MX [r [F [P [EX [CF [CP [BF [BP [JF [JP [MF MP]]]]]]]]]]].
  assert (ambient:environment_bounds G H J X).
  { destruct env as [WG VH GE DE]; constructor;try assumption;intro i;eapply Nat.le_trans;[apply DE|exact MX]. }
  destruct (small_copy _ _ H J X _ _ F ambient JG JF MF) as [F' [SF [MF' JF']]].
  destruct (small_copy _ _ H J X _ _ P ambient JG JP MP) as [P' [SP [MP' JP']]].
  assert (E:CertificateEqualityOperations.witnessed (Refl C) C C) by (repeat split;reflexivity).
  pose (out:=conversion_certificate F' P' (Refl C) E).
  exists r,out,P';split;[reflexivity|]. split; [apply (proj1 (proj1 (cache _ _ _ SF))),CF|].
  split;[apply (proj1 (proj2 (cache _ _ _ SP))),CP|].
  assert (size:certificate_mass (raw out)<=mass_cap J X).
  { unfold mass_cap;pose proof (typed_subject_mass _ _ _ _ F);pose proof (typed_subject_mass _ _ _ _ P);
    cbn [out conversion_certificate raw certificate_mass equality_mass];lia. }
  assert (rank:certificate_rank (raw out)<=S J).
  { eapply Nat.le_trans;[apply literal_bound|]. apply conversion_rank.
    - eapply Nat.le_trans;[apply allowance_bound|lia].
    - eapply Nat.le_trans;[apply allowance_bound|lia].
    - cbn [equality_rank]. pose proof (packet_subject_rank _ _ _ _ P);lia. }
  assert (encode:forall q:Certificate n,certificate_rank q<=S J -> certificate_mass q<=mass_cap J X ->
                           numerical q<code_cap J X).
  { intros q jq mq;unfold numerical,code_cap;apply ReadbackTreeCodeEnvelope.tree_bound.
    pose proof (CertificateQueryEncoding.context_scope _ G).
    pose proof (CertificateMassEncoding.certificate_code_cap _ q (S J) (X+mass_cap J X) jq ltac:(lia)).
    replace (S J+X+mass_cap J X+1) with (S J+(X+mass_cap J X)+1) by lia.
    eapply Nat.le_trans;[eassumption|apply Nat.mul_le_mono_l,mq]. }
  split;apply encode;try assumption;try lia. unfold mass_cap;lia.
Qed.

Lemma fixed_expression e v h : constants e<=16 -> depth e<=24 -> (forall i,v i<=tower h 2) ->
  value e v<=tower (h+3*depth e+3) 2.
Proof.
  intros c d HV.
  eapply Nat.le_trans; [apply (expression_bound e h 16 v);[intro i;eapply Nat.le_trans;[apply HV|apply tower_monotone;lia]|exact c]|].
  rewrite (tower_composition (h+3*depth e) 3 2);apply tower_monotone.
  eapply Nat.le_trans with (m:=40); [lia|]. change (40<=2^16); eapply Nat.le_trans with (m:=2^6);[change (40<=64);lia|apply Nat.pow_le_mono_r;lia].
Qed.

Lemma numerical_ceiling J X h : X<=tower h 2 -> J<=tower h 2 ->
  code_cap J X<=tower (h+J+80) 2.
Proof.
  intros HX HJ.
  pose (base:=Sum (Product (Constant 2) (Power (Input 0) (Constant 2))) (Constant 2)).
  pose proof (fixed_expression base (fun _=>X) h ltac:(unfold base;cbn;lia) ltac:(unfold base;cbn;lia) (fun _=>HX)) as EB.
  change (2*X^2+2<=tower (h+3*3+3) 2) in EB.
  assert (endpt:CertificateEndpointProfiles.endpoint_cap J X<=tower (h+J+15) 2).
  { unfold CertificateEndpointProfiles.endpoint_cap. eapply Nat.le_trans;[apply tower_monotone,EB|].
    rewrite <-tower_composition; replace (J+3+(h+3*3+3)) with (h+J+15) by lia; apply Nat.le_refl. }
  pose (m:=Input 0). pose (j:=Input 1). pose (k:=Input 2).
  pose (eqc:=Sum (Constant 2) (Product (Product (Constant 2) (Sum k (Constant 1))) (Sum k (Constant 2)))).
  pose (mass:=Sum (Sum (Product (Constant 4) m) (Product (Constant 2) (Product m (Sum eqc (Constant 1))))) (Constant 2)).
  pose (tree:=Product (Product (Constant 16) (Sum (Sum (Sum (Sum (Constant 1) j) m) mass) (Constant 1))) mass).
  pose (e:=Power (Constant 2) (Product (Constant 6) (Power (Constant 4) tree))).
  pose (v i:=match i with 0=>X|1=>J|_=>CertificateEndpointProfiles.endpoint_cap J X end).
  assert (inputs:forall i,v i<=tower (h+J+15) 2).
  { intros [|[|i]];unfold v; [eapply Nat.le_trans;[exact HX|]|eapply Nat.le_trans;[exact HJ|]|exact endpt];apply tower_height_monotone;lia. }
  pose proof (fixed_expression e v (h+J+15)
    ltac:(unfold e,tree,mass,eqc,m,j,k;cbn;lia) ltac:(unfold e,tree,mass,eqc,m,j,k;cbn;lia) inputs) as bound.
  change (code_cap J X <= tower ((h+J+15)+3*depth e+3) 2) in bound.
  eapply Nat.le_trans;[exact bound|apply tower_height_monotone;unfold e,tree,mass,eqc,m,j,k;cbn;lia].
Qed.
End ClassifierExposureWitnesses.
Print Assumptions ClassifierExposureWitnesses.serialize.
Print Assumptions ClassifierExposureWitnesses.numerical_ceiling.
