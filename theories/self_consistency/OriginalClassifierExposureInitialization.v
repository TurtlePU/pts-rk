(** The binary source's original typing premises can be open. Descending
    into a product or lambda carries the checked domain into the actual
    declaration environment used to classify that premise. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Rank Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy CertificatePackets CertificateMass
  CertificateRankBounds CertificateSubstitution CertificateRenaming CertificateClassifierErasure CertificateClassifierGrades
  CertificateNativeSafety CertificateCacheCorrectness CertificateHereditaryCache CertificatePayloadCache
  CertificateSpanBudget CertificateSpanPackets CertificateStructureMass CertificateStructureRanks
  CertificateStructureViews CertificateTypingMemory CertificateConvertedBetaMemory CertificateScopedFocus
  CertificateSkeletonViews CertificateSkeletonEndpointCost PositiveNormalizationMemory
  PositiveNormalizationReductionProfile MemoryContextSafety NormalizedLeanBudgets
  ElementaryTowerEnvelopes OriginalMemoryWorkerProfile OriginalClassifierExposure ExplicitCompilerCache ExplicitCompilerPayloadCache
  BinaryTransportBounds ExplicitProofChecker ExplicitRuleCodes ProofBinaryCodec StructuralCodes.

Module OriginalClassifierExposureInitialization.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateSubstitution.CertificateSubstitution CertificateMass.CertificateMass CertificateRankBounds.CertificateRankBounds CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierGrades.CertificateClassifierGrades CertificateNativeSafety.CertificateNativeSafety
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateHereditaryCache.CertificateHereditaryCache
  CertificatePayloadCache.CertificatePayloadCache CertificateSpanBudget.CertificateSpanBudget CertificateSpanPackets.CertificateSpanPackets
  CertificateStructureMass.CertificateStructureMass CertificateStructureRanks.CertificateStructureRanks
  CertificateScopedFocus.CertificateScopedFocus CertificateSkeletonViews.CertificateSkeletonViews
  CertificateSkeletonEndpointCost.CertificateSkeletonEndpointCost CertificateTypingMemory.CertificateTypingMemory
  PositiveNormalizationMemory.PositiveNormalizationMemory PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  NormalizedLeanBudgets.NormalizedLeanBudgets OriginalClassifierExposure.OriginalClassifierExposure
  ExplicitCompilerCache.ExplicitCompilerCache ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache.

Record environment_bounds {n} (G : Ctx nat n) (H : Fin n -> result n) J M : Prop := {
  well_formed : inhabited (@wf nat RankSorts n G);
  valid : valid_environment G H;
  grades : forall i,result_grade (H i)<=J;
  declarations : forall i,structure_mass (snd (H i))<=M
}.

Lemma extend_bounds n (G : Ctx nat n) H J M A a (p : Certificate n) :
  environment_bounds G H J M -> checked G p A (𝓤 a) -> a<=J ->
  certificate_rank p<=J -> structure_mass p<=M ->
  environment_bounds (G&A) (extend H a p) J M.
Proof.
  intros [[WG] HH JH MH] HP JA JP MP; constructor.
  - constructor; eapply wf_cons; [exact WG|apply (checked_typing _ _ _ _ _ HP)].
  - apply extended_valid; assumption.
  - apply extend_grades; assumption.
  - intro i; dependent elimination i as [fzero|fsucc i]; cbn [extend fin_match snd];
      rewrite structure_rename; auto.
Qed.

Lemma product_context n (G : Ctx nat n) H J M A a (P : CertificateFor G A (𝓤 a)) S :
  environment_bounds G H J M -> context_rank G<=J -> transport_rank (raw P)<=J ->
  structure_mass (raw P)<=S -> context_rank (G&A)<=J /\
  environment_bounds (G&A) (extend H a (raw P)) J (Nat.max M S).
Proof.
  intros [WG HH JH MH] JG JP MP.
  pose proof (packet_subject_rank _ _ _ _ P) as JA.
  pose proof (packet_type_rank _ _ _ _ P) as Ja. cbn [maxRankLiteral] in Ja.
  split; [cbn [context_rank]; lia|].
  apply extend_bounds; [constructor; try assumption; intros i; specialize (MH i); lia|
    exact (raw_checked P)|lia|pose proof (literal_bound _ (raw P)); lia|lia].
Qed.

Definition place_bounds (x : place) R J M :=
  match x with Place G p => supported p R /\ exists H,environment_bounds G H J M end.

Lemma head_supported n (p : Certificate n) : forall R, supported p R -> supported (head p) R.
Proof.
  induction p; intros R H; try exact H.
  destruct H as [k [HK [HP _]]]; apply IHp1; eapply supported_mono; [exact HP|lia].
Qed.

Lemma descend_bounds side x y R J M :
  place_checked x -> place_rank x<=J -> place_mass x<=M -> place_bounds x R J M ->
  fst (descend side x)=Some y -> place_bounds y R J M.
Proof.
  destruct x as [n G p]; cbn [place_checked place_rank place_mass place_bounds descend fst].
  intros HP JP MP [BP [H BH]]. rewrite head_value.
  pose proof (head_supported _ p R BP) as BA.
  pose proof (head_mass _ p) as MA. pose proof (head_rank _ p) as JA.
  destruct (head_view _ p G HP) as [HC _].
  destruct (head p); cbn [child]; intro E; try discriminate.
  all: destruct side; injection E as <-; cbn [place_bounds supported] in *.
  all: split; [tauto|]; try (exists H; exact BH).
  all: cbn [check] in HC; repeat rewrite andb_true_iff in HC;
    repeat match goal with H:_ /\ _ |- _=>destruct H end.
  all: repeat match goal with Q : matchesb _ _ _ = true |- _ => apply matchesb_correct in Q end.
  all: exists (extend H n0 c1); eapply extend_bounds; [exact BH|split; assumption| | |].
  all: cbn [certificate_rank maximum fold_right structure_mass] in JA,MA; lia.
Qed.

Theorem locate_context path : forall x y R J M,
  place_checked x -> place_rank x<=J -> place_mass x<=M -> place_bounds x R J M ->
  fst (locate path x)=Some y -> place_bounds y R J M.
Proof.
  induction path as [|side p IH]; intros x y R J M HC HJ HM HB; cbn [locate fst].
  - intro E; injection E as <-; exact HB.
  - destruct (fst (descend side x)) as [z|] eqn:E; cbn [fst]; [|discriminate].
    apply (IH z y R J M (descend_checked _ _ _ HC E));
      [pose proof (descend_rank _ _ _ E); lia|pose proof (descend_mass _ _ _ E); lia|
       exact (descend_bounds _ _ _ _ _ _ HC HJ HM HB E)].
Qed.

(** Use the full original declaration certificates carried from the binders. *)
Definition memories {n} (H : Fin n -> result n) i := certificate_memory (snd (H i)).

Lemma declaration_memories n (G : Ctx nat n) H J M :
  environment_bounds G H J M -> context_rank G<=J ->
  MemoryContextSafety.MemoryContextSafety.declaration_environment G (memories H) (J+2) /\
  forall i,memory_nodes (memories H i)<=4*(2*M)^3.
Proof.
  intros [[WG] HH JH MH] JG; split.
  - intro i; destruct (HH i) as [HP [ES ET]].
    pose proof (CertificateTypingMemory.CertificateTypingMemory.erasure _ _ _ HP) as E.
    unfold memories; split; [now rewrite E,ES|split].
    + replace (J+2) with (S (S J)) by lia.
      apply memory_safe with (H:=H); try assumption.
      specialize (JH i); unfold result_grade in JH; lia.
    + exists (fst (H i)); rewrite E,ES; exact (checked_typing _ _ _ _ _ (HH i)).
  - intro i; unfold memories; eapply Nat.le_trans; [apply memory_structure|].
    apply Nat.mul_le_mono_l, Nat.pow_le_mono_l, Nat.mul_le_mono_l, MH.
Qed.

Definition field_cap J M S := memory_cap J (4*(2*M)^3) S.

(** Every checked product premise or replacement result in this context may
    use the same declarations. Only its own structure bound S changes. *)
Theorem packet_fields n (G : Ctx nat n) t T (P : CertificateFor G t T) H J M S :
  environment_bounds G H J M -> context_rank G<=J -> transport_rank (raw P)<=J ->
  structure_mass (raw P)<=S ->
  OriginalMemoryWorkerProfile.OriginalMemoryWorkerProfile.profiled
    (CertificateConvertedBetaMemory.CertificateConvertedBetaMemory.retained (raw P) (memories H)) (field_cap J M S).
Proof.
  intros BH JG JP MP.
  destruct (declaration_memories _ _ _ _ _ BH JG) as [HD MD].
  destruct BH as [[WG] HH JH MH].
  apply OriginalMemoryWorkerProfile.OriginalMemoryWorkerProfile.bounded_fields.
  unfold field_cap; eapply retained_bound; eauto using raw_checked.
  exact (proj1 (raw_checked P)).
Qed.

Definition binary_span L := 2*L*L*(3*L+1)*(9*L*L+9*L+1+1).

Section Binary.
Variable c : StructuralCodes.code.
Variable HC : ExplicitProofChecker.ExplicitProofChecker.check c=true.
Variables t A : Term nat 0.
Variable E : ExplicitProofChecker.ExplicitProofChecker.claim c=
  ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment
    (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Let source := ready_translation c HC t A E.

Theorem binary_classifier p path n (G : Ctx nat n) (F : Certificate n) :
  ProofBinaryCodec.decode p=Some c -> fst (locate path (Place ε source))=Some (Place G F) ->
  let L:=ProofBinaryCodec.bitlength p in
  let J:=L+4 in let M:=BinaryTransportBounds.BinaryTransportBounds.cache_mass L in
  exists H r (Q : CertificateFor G (type F) (𝓤 r)),
    environment_bounds G H J M /\ check G F=true /\ ready F /\ execute F G H=(r,raw Q) /\
    cached (raw Q) /\ budget Q (binary_span L) /\ context_rank G<=J /\
    transport_rank (raw Q)<=J /\ context_mass G+structure_mass (raw Q)<=M.
Proof.
  intros HD EP L J M.
  pose proof (BinaryTransportBounds.BinaryTransportBounds.ready_checked c HC t A E) as HS; fold source in HS.
  pose proof (BinaryTransportBounds.BinaryTransportBounds.binary_literal c HC t A E p HD) as JS; fold source L in JS.
  pose proof (binary_ready_mass p c HC t A E HD) as MS.
  change (certificate_mass source<=M) in MS.
  assert (baseM : place_mass (Place ε source)<=M).
  { change (structure_mass source<=M); eapply Nat.le_trans; [apply full_mass|exact MS]. }
  assert (baseJ : place_rank (Place ε source)<=L+3) by exact JS.
  assert (base : place_bounds (Place ε source) (binary_span L) J M).
  { split; [exact (binary_ready_support p c HC t A E HD)|].
    exists empty_environment; constructor;
      [constructor; constructor|intro i; inversion i|intro i; inversion i|intro i; inversion i]. }
  assert (WF : place_checked (Place ε source)) by exact HS.
  assert (startJ : place_rank (Place ε source)<=J) by (unfold J; lia).
  pose proof (locate_context path _ _ (binary_span L) J M WF startJ baseM base EP) as [BF [H BH]].
  pose proof (locate_checked path _ _ WF EP) as HF.
  pose proof (locate_ready path (Place ε source) (Place G F) (translation_ready c HC t A E) EP) as readyF.
  destruct (proj2 (locate_bounds path (Place ε source)) (Place G F) EP) as [MF JF].
  change (context_mass G+structure_mass F+length path<=place_mass (Place ε source)) in MF.
  change (Nat.max (context_rank G) (certificate_rank F)<=place_rank (Place ε source)) in JF.
  change (check G F=true) in HF; change (ready F) in readyF.
  pose (FP:= {|raw:=F; raw_checked:=conj HF (conj eq_refl eq_refl)|} :
    CertificateFor G (subject F) (type F)).
  assert (grade : transport_rank F<=J).
  { pose proof (allowance_bound _ F); unfold J; lia. }
  destruct (CertificateStructureViews.CertificateStructureViews.available_graded_classifier
    _ _ _ _ FP H (binary_span L) J (valid _ _ _ _ BH) (proj1 readyF) BF grade)
    as [r [Q [BQ [_ [MQ [JQ [_ EQ]]]]]]].
  pose proof (cached_payload _ F G H readyF) as CQ.
  specialize (EQ G H); change (execute F G H=(r,raw Q)) in EQ; rewrite EQ in CQ.
  exists H,r,Q; repeat apply conj; try assumption.
  - exact (proj1 readyF).
  - exact (proj2 readyF).
  - unfold J; lia.
  - change (structure_mass (raw Q)<structure_mass F) in MQ; lia.
Qed.
End Binary.

Lemma field_cap_tower J M S h : M<=tower h 2 -> S<=tower h 2 ->
  field_cap J M S<=tower (h+J+26) 2.
Proof.
  intros HM HS.
  pose (cube:=fun x=>ElementaryTowerEnvelopes.Product (ElementaryTowerEnvelopes.Constant 4)
    (ElementaryTowerEnvelopes.Power (ElementaryTowerEnvelopes.Product (ElementaryTowerEnvelopes.Constant 2) x)
      (ElementaryTowerEnvelopes.Constant 3))).
  pose (e:=ElementaryTowerEnvelopes.Sum (ElementaryTowerEnvelopes.Product (ElementaryTowerEnvelopes.Constant 2)
    (ElementaryTowerEnvelopes.Product (ElementaryTowerEnvelopes.Sum (cube (ElementaryTowerEnvelopes.Input 0))
      (ElementaryTowerEnvelopes.Constant 1))
      (ElementaryTowerEnvelopes.Power (ElementaryTowerEnvelopes.Constant 3) (cube (ElementaryTowerEnvelopes.Input 1)))))
      (ElementaryTowerEnvelopes.Constant 2)).
  pose proof (ElementaryTowerEnvelopes.expression_bound e h 4 (fun i=>match i with 0=>M|_=>S end)
    ltac:(intros [|i]; [eapply Nat.le_trans; [exact HM|apply tower_monotone; lia]|
      eapply Nat.le_trans; [exact HS|apply tower_monotone; lia]])
    ltac:(unfold e,cube; reflexivity)) as HE.
  change (2*((4*(2*M)^3+1)*3^(4*(2*S)^3))+2<=tower (h+21) 11) in HE.
  unfold field_cap,memory_cap; eapply Nat.le_trans; [apply tower_monotone; exact HE|].
  rewrite <-tower_composition; replace (h+J+26) with (J+3+(h+21)+2) by lia.
  rewrite (tower_composition (J+3+(h+21)) 2 2); apply tower_monotone; change (11<=16); lia.
Qed.

End OriginalClassifierExposureInitialization.
Print Assumptions OriginalClassifierExposureInitialization.product_context.
Print Assumptions OriginalClassifierExposureInitialization.locate_context.
Print Assumptions OriginalClassifierExposureInitialization.declaration_memories.
Print Assumptions OriginalClassifierExposureInitialization.packet_fields.
Print Assumptions OriginalClassifierExposureInitialization.binary_classifier.
Print Assumptions OriginalClassifierExposureInitialization.field_cap_tower.
