(** Transport an original classifier to a product along a counted reduction.
    The actual converted application uses the transported product's two
    premises. Retained typing memory ignores the interiors of equality codes. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds Rank Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateAdequacy CertificateMass CertificateRankBounds CertificateEqualityOperations
  CertificateInversion CertificateSpanBudget CertificateSpanPackets CertificateHereditaryCache
  CertificateClassifierErasure CertificateClassifierGrades CertificateCacheCorrectness
  CertificateStructureMass CertificateStructureRanks CertificateStructurePackets
  CertificateStructureViews CertificateStructurePaths CertificateProfileEquality
  CertificateTypingSkeleton CertificateTypingMemory CertificateConvertedBetaMemory
  PositiveNormalizationReductionProfile PositiveNormalizationMemory PositiveNormalizationMemoryBounds
  PositiveNormalizationMemoryConfluence PositiveNormalizationMemoryReduction
  MemoryContextCompletion MemoryContextSafety MemoryContextBounds NormalizedNativeProfile
  NormalizedLeanBudgets OriginalNeutralClassifierOrigin OriginalMemoryWorkerProfile.

Module OriginalClassifierExposure.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificateRankBounds.CertificateRankBounds
  CertificateEqualityOperations.CertificateEqualityOperations CertificateInversion.CertificateInversion
  CertificateSpanPackets.CertificateSpanPackets CertificateHereditaryCache.CertificateHereditaryCache
  CertificateClassifierErasure.CertificateClassifierErasure CertificateClassifierGrades.CertificateClassifierGrades
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateStructureMass.CertificateStructureMass
  CertificateStructureRanks.CertificateStructureRanks CertificateStructurePackets.CertificateStructurePackets
  CertificateStructurePaths.CertificateStructurePaths CertificateTypingSkeleton.CertificateTypingSkeleton
  CertificateTypingMemory.CertificateTypingMemory PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  PositiveNormalizationMemory.PositiveNormalizationMemory PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence NormalizedLeanBudgets.NormalizedLeanBudgets
  CertificateConvertedBetaMemory.CertificateConvertedBetaMemory.

Lemma memory_strip n (p : Certificate n) : certificate_memory (strip p)=certificate_memory p.
Proof. induction p; cbn [strip certificate_memory]; unfold attach_type; cbn [type]; rewrite ?IHp1,?IHp2; reflexivity. Qed.

Lemma memory_structure n (p : Certificate n) :
  memory_nodes (certificate_memory p)<=4*(2*structure_mass p)^3.
Proof.
  rewrite <-(memory_strip _ p). eapply Nat.le_trans; [apply memory_cubic_mass|].
  apply Nat.mul_le_mono_l, Nat.pow_le_mono_l, strip_mass.
Qed.

Definition memory_cap J D S := tower (J+3) (2*((D+1)*3^(4*(2*S)^3))+2).

Lemma retained_bound n (G : Ctx nat n) (p : Certificate n) H D J V S :
  @Preservation.wf nat RankSorts n G -> check G p=true -> valid_environment G H ->
  context_rank G<=J -> transport_rank p<=J -> (forall i,result_grade (H i)<=J) ->
  MemoryContextSafety.MemoryContextSafety.declaration_environment G D (J+2) ->
  (forall i,memory_nodes (D i)<=V) -> structure_mass p<=S ->
  Bounded (retained p D) (memory_cap J V S).
Proof.
  intros WG HP HE JG JP JH JD VD SP.
  pose proof (memory_safe _ p G H J WG HP HE JG (Nat.le_trans _ _ _ (literal_bound _ p) JP) JH) as HS.
  pose proof (CertificateAdequacy.certificate_sound _ _ HP) as HT.
  rewrite <-(CertificateTypingMemory.CertificateTypingMemory.erasure _ _ _ HP) in HT.
  replace (J+2) with (Datatypes.S (Datatypes.S J)) in JD by lia.
  pose proof (MemoryContextSafety.MemoryContextSafety.safe _ _ _ _ _ _ WG HT JD HS) as CS.
  assert (CT : @Typing.typ nat RankSorts n G (erase (retained p D)) (type p)).
  { unfold retained; now rewrite MemoryContextCompletion.MemoryContextCompletion.erasure. }
  pose proof (NormalizedNativeProfile.NormalizedNativeProfile.rank_safe_memory_normal _ _ _ _ _ WG CT CS) as HN.
  apply (bounded_normal _ _ _ _ (memory_rounds_reduces _ _ _) HN).
  unfold memory_cap; replace (J+3) with (Datatypes.S (Datatypes.S (Datatypes.S J))) by lia.
  eapply Nat.le_trans; [apply memory_rounds_nodes|apply tower_monotone].
  pose proof (MemoryContextBounds.MemoryContextBounds.size _ (certificate_memory p) D V VD) as HC.
  assert (HN' : memory_nodes (certificate_memory p)<=4*(2*S)^3).
  { eapply Nat.le_trans; [apply memory_structure|].
    apply Nat.mul_le_mono_l, Nat.pow_le_mono_l, Nat.mul_le_mono_l, SP. }
  assert (HP' : 3^memory_nodes (certificate_memory p)<=3^(4*(2*S)^3))
    by (apply Nat.pow_le_mono_r; lia).
  unfold retained; nia.
Qed.

Lemma parts_peel n (p : Certificate n) : parts (fst (peel p))=parts p.
Proof.
  induction p; cbn [peel fst parts]; try reflexivity.
  destruct (peel p1) as [q link]; exact IHp1.
Qed.

Definition entry_mass X M := X*(M+M+3+(M+1)*X).
Definition output_mass K k M := entry_mass (path_mass K k M) M.

(** This operation takes any checked product packet, including the endpoint
    of a weak-head exposure. Its estimate depends only on the two input
    structure bounds, independently of the method used to expose the head. *)
Theorem reenter n (G : Ctx nat n) A B u r H R RU X M J
  (P : CertificateFor G (Π A B) (𝓤 r)) (U : CertificateFor G u A) :
  core (raw P) -> budget P R -> transport_rank (raw P)<=J -> structure_mass (raw P)<=X ->
  core (raw U) -> budget U RU -> transport_rank (raw U)<=J -> structure_mass (raw U)<=M ->
  context_rank G<=J -> context_mass G<=M ->
  exists a b (PA : CertificateFor G A (𝓤 a)) (PB : CertificateFor (G&A) B (𝓤 b)),
    parts (raw P)=(a,(b,(raw PA,raw PB))) /\
    structure_mass (raw PA)+structure_mass (raw PB)<=X /\
    transport_rank (raw PA)<=J /\ transport_rank (raw PB)<=J /\
    cached (raw PA) /\ cached (raw PB) /\ budget PA R /\ budget PB R /\
    (forall C f (F : CertificateFor G f C) e (HE : witnessed e C (Π A B)),
      execute (raw (application_certificate (conversion_certificate F P e HE) U)) G H=
        (b,raw (substitution_certificate PB U))) /\
    cached (raw (substitution_certificate PB U)) /\ budget (substitution_certificate PB U) (R+RU) /\
    transport_rank (raw (substitution_certificate PB U))<=J /\
    structure_mass (raw (substitution_certificate PB U))<=entry_mass X M.
Proof.
  intros CP BP JP MP CU BU JU MU JG MG.
  destruct (CertificateStructureViews.CertificateStructureViews.product_graded_view_exact
    _ _ _ _ _ P R J CP BP JP) as
    [a [b [PA [PB [l [EP [Bl [BA [BB [_ [_ [_ [MAB [CA [CB [JA [JB _]]]]]]]]]]]]]]]]].
  assert (PE : parts (raw P)=(a,(b,(raw PA,raw PB)))).
  { rewrite <-(parts_peel _ (raw P)),EP; reflexivity. }
  exists a,b,PA,PB; repeat apply conj; try assumption.
  - lia.
  - eapply budget_mono; [exact BA|lia].
  - eapply budget_mono; [exact BB|lia].
  - intros C f F e HE; cbn [application_certificate conversion_certificate raw execute snd]; rewrite PE; reflexivity.
  - apply substituted_cached; assumption.
  - apply substitution_budget; [eapply budget_mono; [exact BB|lia]|exact BU].
  - apply substitution_packet_rank; assumption.
  - unfold entry_mass; eapply Nat.le_trans; [apply substitution_packet_mass|].
    apply Nat.mul_le_mono; [lia|].
    pose proof (typed_subject_mass _ _ _ _ U).
    assert (S (nodes u)*structure_mass (raw PB)<=(M+1)*X)
      by (apply Nat.mul_le_mono; lia).
    lia.
Qed.

Lemma entry_mass_quartic X M : entry_mass X M+M+4<=(X+M+4)^4.
Proof.
  set (Z:=X+M+4).
  assert (X<=Z) by (unfold Z; lia).
  assert (M+1<=Z) by (unfold Z; lia).
  assert (M+4<=Z) by (unfold Z; lia).
  assert (4<=Z) by (unfold Z; lia).
  assert ((M+1)*X<=Z*Z) by (apply Nat.mul_le_mono; lia).
  assert (2*M+3<=2*Z) by lia.
  assert (entry_mass X M<=Z*(3*Z*Z)).
  { unfold entry_mass; apply Nat.mul_le_mono; nia. }
  assert (4*Z^3<=Z*Z^3) by (apply Nat.mul_le_mono_r; lia).
  assert (Z^1<=Z^3) by (apply Nat.pow_le_mono_r; lia).
  clearbody Z; clear -H2 H1 H5 H6 H7; cbn [Nat.pow] in *; nia.
Qed.

(** The count k is the length of the supplied original reduction. The
    successor's cache, rank, span and structure can be passed directly
    to the next instance. Both product premises come from the same peel. *)
Theorem expose n (G : Ctx nat n) C A B u r H k R RU M K J V
  (Q : CertificateFor G C (𝓤 r)) (U : CertificateFor G u A) :
  Steps k C (Π A B) -> Profile C V K -> valid_environment G H ->
  cached (raw Q) -> budget Q R -> structure_mass (raw Q)<=M -> context_mass G<=M ->
  2^K+64<=M -> context_rank G<=J -> transport_rank (raw Q)<=J ->
  core (raw U) -> budget U RU -> structure_mass (raw U)<=M -> transport_rank (raw U)<=J ->
  exists (P : CertificateFor G (Π A B) (𝓤 r)) a b
    (PA : CertificateFor G A (𝓤 a)) (PB : CertificateFor (G&A) B (𝓤 b)) R'
    e (HE : witnessed e C (Π A B)),
    parts (raw P)=(a,(b,(raw PA,raw PB))) /\
    equality_rank e<=J /\ equality_mass e<=(k+1)*(K+2) /\
    structure_mass (raw PA)+structure_mass (raw PB)<=path_mass K k M /\
    transport_rank (raw PA)<=J /\ transport_rank (raw PB)<=J /\
    cached (raw PA) /\ cached (raw PB) /\ budget PA R' /\ budget PB R' /\
    R'+1<=(8*K+1)^k*(R+1) /\
    (forall f (F : CertificateFor G f C),
      execute (raw (application_certificate (conversion_certificate F P e HE) U)) G H=
        (b,raw (substitution_certificate PB U))) /\
    cached (raw (substitution_certificate PB U)) /\ budget (substitution_certificate PB U) (R'+RU) /\
    transport_rank (raw (substitution_certificate PB U))<=J /\
    structure_mass (raw (substitution_certificate PB U))<=output_mass K k M.
Proof.
  intros HS HP HH CQ BQ MQ MG HK JG JQ CU BU MU JU.
  destruct (ranked_counted_path _ _ _ _ HS G _ Q H R M K V J HH CQ BQ MQ MG HP HK JG JQ)
    as [R' [P [JP [CP [BP [bound MP]]]]]].
  destruct (reenter _ G A B u r H R' RU _ M J P U (cached_core _ _ CP) BP JP MP
    CU BU JU MU JG MG) as [a [b [PA [PB E]]]].
  destruct (CertificateProfileEquality.CertificateProfileEquality.counted_witness
    _ _ _ _ HS V K J HP (Nat.le_trans _ _ _ (packet_subject_rank _ _ _ _ Q) JQ))
    as [e [HE [ME JE]]].
  exists P,a,b,PA,PB,R',e,HE; unfold output_mass; intuition.
Qed.

End OriginalClassifierExposure.
Print Assumptions OriginalClassifierExposure.memory_strip.
Print Assumptions OriginalClassifierExposure.retained_bound.
Print Assumptions OriginalClassifierExposure.reenter.
Print Assumptions OriginalClassifierExposure.entry_mass_quartic.
Print Assumptions OriginalClassifierExposure.expose.
