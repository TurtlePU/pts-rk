(** All counted original reductions of the binary subject have bounded
    instruction programs. Locate a typing premise of the computed reduct
    certificate and carry its original context and actual stored classifier. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import Syntax Context Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes CertificatePackets
  CertificateMass CertificateRankBounds CertificateConversionBounds CertificateSpanBudget CertificateSpanPackets
  CertificateClassifierErasure CertificateCacheCorrectness CertificateHereditaryCache CertificatePayloadCache
  CertificateStructureMass CertificateStructureRanks CertificateStructureViews CertificateParallelTraces
  CertificateEndpointProfiles CertificateScopedFocus CertificateQueryEncoding CertificateSerialization
  ExplicitCompilerPayloadCache ExplicitCompilerCache BinaryTransportBounds BinaryTransportExecution
  BinaryTransportQueries OriginalClassifierExposureInitialization ProofBinaryCodec ExplicitProofChecker
  ExplicitRuleCodes PositiveNormalizationReductionProfile.

Module BinaryReductClassifierOrigins.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets CertificateMass.CertificateMass
  CertificateRankBounds.CertificateRankBounds CertificateConversionBounds.CertificateConversionBounds
  CertificateSpanBudget.CertificateSpanBudget CertificateSpanPackets.CertificateSpanPackets
  CertificateClassifierErasure.CertificateClassifierErasure CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateHereditaryCache.CertificateHereditaryCache CertificatePayloadCache.CertificatePayloadCache
  CertificateStructureMass.CertificateStructureMass CertificateStructureRanks.CertificateStructureRanks
  CertificateParallelTraces.CertificateParallelTraces CertificateEndpointProfiles.CertificateEndpointProfiles
  CertificateScopedFocus.CertificateScopedFocus CertificateQueryEncoding.CertificateQueryEncoding
  OriginalClassifierExposureInitialization.OriginalClassifierExposureInitialization
  ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.

Lemma rounds_mass n (e : EqualityCode n) : rounds e<=equality_mass e.
Proof. induction e; cbn [rounds equality_mass]; lia. Qed.

Lemma span_mass n (p : Certificate n) : raw_budget p<=certificate_mass p.
Proof.
  induction p; cbn [raw_budget certificate_mass]; try lia.
  pose proof (rounds_mass _ e); lia.
Qed.

(** Every premise found by a path carries both the visible packet and the
    classifier unchanged, including the original domains of its open context. *)
Definition origin {n} (G : Ctx nat n) (F : Certificate n) J M :=
  exists H r (Q : CertificateFor G (type F) (𝓤 r)),
    environment_bounds G H J M /\ check G F=true /\ ready F /\
    execute F G H=(r,raw Q) /\ cached (raw Q) /\
    supported F M /\ budget Q M /\ context_rank G<=J /\
    transport_rank F<=J /\ transport_rank (raw Q)<=J /\
    context_mass G+structure_mass F<=M /\ context_mass G+structure_mass (raw Q)<=M.

Theorem locate_origin (src : Certificate 0) path n (G : Ctx nat n) (F : Certificate n) J M :
  check ε src=true -> ready src -> S (certificate_rank src)<=J -> certificate_mass src<=M ->
  fst (locate path (Place ε src))=Some (Place G F) -> origin G F J M.
Proof.
  intros HC HR HJ HM EP.
  assert (baseM : place_mass (Place ε src)<=M).
  { change (structure_mass src<=M); eapply Nat.le_trans; [apply full_mass|exact HM]. }
  assert (baseJ : place_rank (Place ε src)<=J) by (change (certificate_rank src<=J); lia).
  assert (base : place_bounds (Place ε src) M J M).
  { split.
    - eapply supported_mono; [apply (checked_supported _ _ ε HC)|pose proof (span_mass _ src); lia].
    - exists ExplicitCompilerCache.ExplicitCompilerCache.empty_environment; constructor;
        [constructor; constructor|intro i; inversion i|intro i; inversion i|intro i; inversion i]. }
  assert (WF : place_checked (Place ε src)) by exact HC.
  destruct (locate_context path _ _ M J M WF baseJ baseM base EP) as [BF [H BH]].
  pose proof (locate_checked path _ _ WF EP) as CF.
  pose proof (locate_ready path (Place ε src) (Place G F) HR EP) as RF.
  destruct (proj2 (locate_bounds path (Place ε src)) (Place G F) EP) as [MF JF].
  change (context_mass G+structure_mass F+length path<=place_mass (Place ε src)) in MF.
  change (Nat.max (context_rank G) (certificate_rank F)<=certificate_rank src) in JF.
  change (check G F=true) in CF; change (ready F) in RF.
  pose (FP:= {|raw:=F; raw_checked:=conj CF (conj eq_refl eq_refl)|} :
    CertificateFor G (subject F) (type F)).
  assert (grade : transport_rank F<=J) by (pose proof (allowance_bound _ F); lia).
  destruct (CertificateStructureViews.CertificateStructureViews.available_graded_classifier
    _ _ _ _ FP H M J (valid _ _ _ _ BH) (proj1 RF) BF grade) as [r [Q [BQ [_ [MQ [JQ [_ EQ]]]]]]].
  pose proof (cached_payload _ F G H RF) as CQ; specialize (EQ G H).
  change (execute F G H=(r,raw Q)) in EQ; rewrite EQ in CQ.
  change (structure_mass (raw Q)<structure_mass F) in MQ.
  exists H,r,Q; repeat apply conj; try assumption; try lia; [exact (proj1 RF)|exact (proj2 RF)].
Qed.

Section Binary.
Variable c : StructuralCodes.code.
Variable HC : ExplicitProofChecker.ExplicitProofChecker.check c=true.
Variables t A : Term nat 0.
Variable E : ExplicitProofChecker.ExplicitProofChecker.claim c=
  ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment
    (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Let src:=ready_translation c HC t A E.
Variable p : nat.
Let L:=ProofBinaryCodec.bitlength p.
Let fuel:=endpoint_cap (L+4) (BinaryTransportBounds.BinaryTransportBounds.code_bound L).

(** A supplied parallel program may contain arbitrarily many reflexive
    instructions. For this interface its length is an explicit premise. *)
Theorem parallel_origins ss u : ProofBinaryCodec.decode p=Some c ->
  run ss (subject src)=Some u -> length ss<=BinaryTransportBounds.BinaryTransportBounds.source_profile L ->
  exists out, fst (BinaryTransportExecution.BinaryTransportExecution.execute fuel ss src)=Some out /\
    matches out u (type src) /\ forall path n (G : Ctx nat n) F,
      fst (locate path (Place ε out))=Some (Place G F) ->
      origin G F (L+5) (BinaryTransportExecution.BinaryTransportExecution.resource_bound L).
Proof.
  intros HD HS HL.
  destruct (BinaryTransportExecution.BinaryTransportExecution.binary_execution c HC t A E p ss u HD HS HL)
    as [out [EO [CO [MO [BO WO]]]]].
  pose proof (BinaryTransportQueries.BinaryTransportQueries.binary_output_rank
     c HC t A E p ss u out HD HS HL EO) as JO; fold L in JO.
  pose proof (BinaryTransportQueries.BinaryTransportQueries.execute_ready _ _ _ _ (translation_ready c HC t A E) EO) as RO.
  exists out; split; [exact EO|split; [exact MO|]].
  intros path n G F EP; apply (locate_origin out path n G F); try assumption.
  - lia.
  - eapply Nat.le_trans; [apply certificate_mass_encoded|exact BO].
Qed.

(** For a counted original beta reduction the binary profile gives the
    length bound and the proof constructs a program of exactly that length. *)
Theorem counted_origins k u : ProofBinaryCodec.decode p=Some c -> Steps k (subject src) u ->
  exists ss out, length ss=k /\ run ss (subject src)=Some u /\
    fst (BinaryTransportExecution.BinaryTransportExecution.execute fuel ss src)=Some out /\
    matches out u (type src) /\ forall path n (G : Ctx nat n) F,
      fst (locate path (Place ε out))=Some (Place G F) ->
      origin G F (L+5) (BinaryTransportExecution.BinaryTransportExecution.resource_bound L).
Proof.
  intros HD HS; pose proof (BinaryTransportBounds.BinaryTransportBounds.binary_profile c HC t A E p HD) as HP.
  pose proof (proj1 (HP k u HS)) as HK.
  assert (HT : path k (subject src) u).
  { clear HK HP. induction HS; [constructor|econstructor; [apply Confluence.step_par_step; eassumption|assumption]]. }
  destruct (path_trace _ _ _ _ HT) as [ss [HL [ES _]]].
  destruct (parallel_origins ss u HD ES ltac:(rewrite HL; exact HK)) as [out [EO [MO O]]].
  exists ss,out; split; [exact HL|split; [exact ES|split; [exact EO|split; assumption]]].
Qed.
End Binary.
End BinaryReductClassifierOrigins.
Print Assumptions BinaryReductClassifierOrigins.locate_origin.
Print Assumptions BinaryReductClassifierOrigins.parallel_origins.
Print Assumptions BinaryReductClassifierOrigins.counted_origins.
