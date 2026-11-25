(** A literal occurrence in any reduct of the closed binary subject has an
    original typing premise in its computed binder context. At an application
    the two sibling premises determine the actual domain and codomain, the
    consumed argument and the exact instantiated classifier. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import ElementaryTowerEnvelopes StructuralCodes NativeProofCodes CertificatePackets
  CertificateMass CertificateClassifierErasure CertificateCacheCorrectness CertificateRankBounds
  CertificateStructureMass CertificateStructureRanks CertificateSpanPackets CertificateHereditaryCache
  CertificatePayloadCache CertificateInversion CertificateStructureViews CertificateParallelSpans
  CertificateSkeletonViews CertificateSkeletonReady CertificateScopedFocus CertificateTermFocus
  ScopedTermZipper CertificateParallelTraces CertificateEndpointProfiles PositiveNormalizationReductionProfile
  ExplicitProofChecker ExplicitRuleCodes ExplicitCompilerPayloadCache ProofBinaryCodec BinaryTransportBounds
  BinaryTransportExecution BinaryReductClassifierOrigins OriginalMemoryWorkerProfile OriginalClassifierExposure
  OriginalClassifierExposureInitialization.

Module BinaryReductApplicationOrigins.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets CertificateMass.CertificateMass
  CertificateClassifierErasure.CertificateClassifierErasure CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateRankBounds.CertificateRankBounds CertificateStructureMass.CertificateStructureMass
  CertificateStructureRanks.CertificateStructureRanks CertificateSpanPackets.CertificateSpanPackets
  CertificateHereditaryCache.CertificateHereditaryCache CertificatePayloadCache.CertificatePayloadCache
  CertificateInversion.CertificateInversion CertificateSkeletonViews.CertificateSkeletonViews
  CertificateScopedFocus.CertificateScopedFocus CertificateTermFocus.CertificateTermFocus
  ScopedTermZipper.ScopedTermZipper CertificateParallelTraces.CertificateParallelTraces
  CertificateEndpointProfiles.CertificateEndpointProfiles PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache BinaryReductClassifierOrigins.BinaryReductClassifierOrigins
  OriginalClassifierExposure.OriginalClassifierExposure OriginalClassifierExposureInitialization.OriginalClassifierExposureInitialization.

Lemma zipper_origin (out : Certificate 0) n (z : zipper n 0) (v : Term nat n) J M :
  check ε out=true -> subject out=plug z v ->
  (forall path n (G : Ctx nat n) F,fst (locate path (Place ε out))=Some (Place G F) -> origin G F J M) ->
  exists F, fst (locate (address z) (Place ε out))=Some (Place (scope z ε) F) /\
    subject F=v /\ origin (scope z ε) F J M.
Proof.
  intros HO ES O.
  assert (W : walk (address z) (subject_node (Place ε out))=Some (Node (scope z ε) v)).
  { change (walk (address z) (Node ε (subject out))=Some (Node (scope z ε) v)); rewrite ES; apply walk_plug. }
  destruct (occurrence_covered (address z) (Place ε out) _ HO W) as [y [EY [EN _]]].
  pose (property:=fun N=>match N with Node G t=>exists F,
    fst (locate (address z) (Place ε out))=Some (Place G F) /\ subject F=t /\ origin G F J M end).
  assert (P : property (subject_node y)).
  { destruct y as [m G F]; exists F; split; [exact EY|split; [reflexivity|exact (O _ _ _ _ EY)]]. }
  rewrite EN in P; exact P.
Qed.

Definition resources {n G t T} (P : @CertificateFor n G t T) J M :=
  budget P M /\ transport_rank (raw P)<=J /\ structure_mass (raw P)<=M.

Definition classified {n G t T} (P : @CertificateFor n G t T) H r
  (Q : CertificateFor G T (𝓤 r)) J M :=
  ready (raw P) /\ resources P J M /\ execute (raw P) G H=(r,raw Q) /\
  cached (raw Q) /\ resources Q J M.

Lemma classifier n (G : Ctx nat n) t T (P : CertificateFor G t T) H J M :
  valid_environment G H -> ready (raw P) -> resources P J M ->
  exists r (Q : CertificateFor G T (𝓤 r)), classified P H r Q J M.
Proof.
  intros HH RD [BP [JP MP]].
  destruct (CertificateStructureViews.CertificateStructureViews.available_graded_classifier
    _ _ _ _ P H M J HH (proj1 RD) BP JP) as [r [Q [BQ [_ [MQ [JQ [_ EQ]]]]]]].
  specialize (EQ G H); pose proof (cached_payload _ (raw P) G H RD) as CQ; rewrite EQ in CQ.
  exists r,Q; unfold classified,resources; split; [exact RD|]; repeat apply conj; try assumption; lia.
Qed.

Definition profile_cap J M := field_cap J M (M+entry_mass M M).
Lemma profile_cap_tower J M h : M<=tower h 2 -> profile_cap J M<=tower (h+J+37) 2.
Proof.
  intro HM.
  pose (x:=ElementaryTowerEnvelopes.Input 0).
  pose (e:=ElementaryTowerEnvelopes.Power (ElementaryTowerEnvelopes.Sum
    (ElementaryTowerEnvelopes.Sum x x) (ElementaryTowerEnvelopes.Constant 4))
    (ElementaryTowerEnvelopes.Constant 4)).
  pose proof (ElementaryTowerEnvelopes.expression_bound e h 4 (fun _=>M)
    ltac:(intro; eapply Nat.le_trans; [exact HM|apply tower_monotone; lia])
    ltac:(unfold e,x; reflexivity)) as HE.
  change ((M+M+4)^4<=tower (h+9) 7) in HE.
  assert (S0 : M+entry_mass M M<=tower (h+11) 2).
  { eapply Nat.le_trans; [pose proof (entry_mass_quartic M M); eapply Nat.le_trans; [|exact HE]; lia|].
    replace (h+11) with (h+9+2) by lia; rewrite (tower_composition (h+9) 2 2);
      apply tower_monotone; change (7<=16); lia. }
  unfold profile_cap; replace (h+J+37) with (h+11+J+26) by lia.
  apply field_cap_tower; [eapply Nat.le_trans; [exact HM|apply tower_height_monotone; lia]|exact S0].
Qed.

Definition profiled {n} (t : Term nat n) J M := Profile t (profile_cap J M) (profile_cap J M).

Lemma packet_profiles n (G : Ctx nat n) t T (P : CertificateFor G t T) H J M :
  environment_bounds G H J M -> context_rank G<=J -> transport_rank (raw P)<=J ->
  structure_mass (raw P)<=M+entry_mass M M -> profiled t J M /\ profiled T J M.
Proof.
  intros EH JG JP MP. unfold profiled,profile_cap.
  apply OriginalMemoryWorkerProfile.OriginalMemoryWorkerProfile.packet_profiles with (P:=P) (H:=memories H).
  exact (packet_fields _ _ _ _ P H J M _ EH JG JP MP).
Qed.

Definition all_profiles {n} (f u A : Term nat n) (B : Term nat (S n)) (T : Term nat n) J M :=
  profiled (app f u) J M /\ profiled T J M /\ profiled f J M /\ profiled (Π A B) J M /\
  profiled u J M /\ profiled A J M /\ profiled B J M /\ profiled (B ◁ u) J M.

(** The root certificate may end with conversions. Its visible classifier
    T is connected to the direct rule's B[u] by the peeled conversion span. *)
Definition application_data n (G : Ctx nat n) f u (p : Certificate n) J M : Prop :=
  exists H T (P : CertificateFor G (app f u) T) r (PC : CertificateFor G T (𝓤 r))
    A B (F : CertificateFor G f (Π A B)) (U : CertificateFor G u A)
    s (FC : CertificateFor G (Π A B) (𝓤 s)) d (UC : CertificateFor G A (𝓤 d))
    a b (PA : CertificateFor G A (𝓤 a)) (PB : CertificateFor (G&A) B (𝓤 b)) k,
    raw P=p /\ environment_bounds G H J M /\ context_rank G<=J /\ context_mass G<=M /\
    classified P H r PC J M /\ classified F H s FC J M /\ classified U H d UC J M /\
    fst (peel p)=ApplicationRule f u A B (raw F) (raw U) /\
    parts (raw FC)=(a,(b,(raw PA,raw PB))) /\
    k<=M /\ CertificateParallelSpans.CertificateParallelSpans.span k (B ◁ u) T /\
    cached (raw PA) /\ resources PA J M /\ cached (raw PB) /\ resources PB J M /\
    execute (raw (application_certificate F U)) G H=(b,raw (substitution_certificate PB U)) /\
    cached (raw (substitution_certificate PB U)) /\ budget (substitution_certificate PB U) (M+M) /\
    transport_rank (raw (substitution_certificate PB U))<=J /\
    structure_mass (raw (substitution_certificate PB U))<=entry_mass M M /\ all_profiles f u A B T J M.

Theorem application n (G : Ctx nat n) f u (p : Certificate n) J M :
  subject p=app f u -> origin G p J M -> application_data n G f u p J M.
Proof.
  intros ES [H [r [PC [EH [CP [RP [EP [CC [BP [BC [JG [JP [JC [MP MC]]]]]]]]]]]]]].
  pose (P:= {|raw:=p;raw_checked:=conj CP (conj ES eq_refl)|} : CertificateFor G (app f u) (type p)).
  destruct (CertificateStructureViews.CertificateStructureViews.application_graded_view_exact
    _ _ _ _ _ P M J (cached_core _ _ (proj1 RP)) BP JP) as
    (A & B & F & U & k & APP & K & BF & BU & SP & _ & _ & MFU & CF & CU & JF & JU).
  change (fst (peel p)=ApplicationRule f u A B (raw F) (raw U)) in APP.
  change (structure_mass (raw F)+structure_mass (raw U)<=structure_mass p) in MFU.
  pose proof (CertificateSkeletonReady.CertificateSkeletonReady.head_payloads _ p (proj2 RP)) as PP.
  rewrite head_peel,APP in PP; cbn [payloads] in PP; destruct PP as [PF PU].
  assert (RF : resources F J M).
  { unfold resources; split; [eapply budget_mono; [exact BF|lia]|split; [exact JF|lia]]. }
  assert (RU : resources U J M).
  { unfold resources; split; [eapply budget_mono; [exact BU|lia]|split; [exact JU|lia]]. }
  destruct (classifier _ _ _ _ F H J M (valid _ _ _ _ EH) (conj CF PF) RF) as [s [FC HF]].
  destruct (classifier _ _ _ _ U H J M (valid _ _ _ _ EH) (conj CU PU) RU) as [d [UC HU]].
  pose proof HF as [_ [_ [EF [CFC [BFC [JFC MFC]]]]]].
  destruct (reenter _ G A B u s H M M M M J FC U (cached_core _ _ CFC) BFC JFC MFC
    (cached_core _ _ CU) (proj1 RU) JU (proj2 (proj2 RU)) JG ltac:(lia)) as
    (a & b & PA & PB & EX & MAB & JA & JB & CA & CB & BA & BB & _ & CR & BR & JR & MR).
  exists H,(type p),P,r,PC,A,B,F,U,s,FC,d,UC,a,b,PA,PB,k.
  assert (ROOT : classified P H r PC J M).
  { unfold classified,resources; split; [exact RP|].
    cbn [P raw]; repeat apply conj; try assumption; lia. }
  split; [reflexivity|]. split; [exact EH|]. split; [exact JG|]. split; [lia|].
  split; [exact ROOT|]. split; [exact HF|]. split; [exact HU|].
  split; [exact APP|]. split; [exact EX|]. split; [exact K|]. split; [exact SP|].
  split; [exact CA|]. split; [unfold resources; repeat split; try assumption; lia|].
  split; [exact CB|]. split; [unfold resources; repeat split; try assumption; lia|].
  split.
  - cbn [application_certificate raw execute]; rewrite EF; cbn [snd]; rewrite EX; reflexivity.
  - split; [exact CR|split; [exact BR|split; [exact JR|split; [exact MR|]]]].
    destruct (product_context _ G H J M A a PA M EH JG JA ltac:(lia)) as [JGA EHA].
    rewrite Nat.max_id in EHA.
    destruct (packet_profiles _ _ _ _ P H J M EH JG JP ltac:(cbn [P raw]; lia)) as [Hp HT].
    destruct (packet_profiles _ _ _ _ F H J M EH JG JF ltac:(lia)) as [Hf Hprod].
    destruct (packet_profiles _ _ _ _ U H J M EH JG JU ltac:(lia)) as [Hu HA].
    destruct (packet_profiles _ _ _ _ PB _ J M EHA JGA JB ltac:(lia)) as [HB _].
    destruct (packet_profiles _ _ _ _ (substitution_certificate PB U) H J M EH JG JR ltac:(lia)) as [HBu _].
    unfold all_profiles; tauto.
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

Theorem occurrences k reduct : ProofBinaryCodec.decode p=Some c -> Steps k (subject src) reduct ->
  exists ss out, length ss=k /\ run ss (subject src)=Some reduct /\
    fst (BinaryTransportExecution.BinaryTransportExecution.execute
      (endpoint_cap (L+4) (BinaryTransportBounds.BinaryTransportBounds.code_bound L)) ss src)=Some out /\
    forall n (z : zipper n 0) (v : Term nat n), reduct=plug z v ->
      exists F,fst (locate (address z) (Place ε out))=Some (Place (scope z ε) F) /\ subject F=v /\
        origin (scope z ε) F (L+5) (BinaryTransportExecution.BinaryTransportExecution.resource_bound L).
Proof.
  intros HD HS.
  destruct (counted_origins c HC t A E p k reduct HD HS) as [ss [out [HL [ES [EO [[SO _] O]]]]]].
  pose proof (O nil 0 ε out eq_refl) as [_ [_ [_ [_ [CO _]]]]].
  exists ss,out; split; [exact HL|split; [exact ES|split; [exact EO|]]].
  intros n z v Ev; apply (zipper_origin out n z v); [exact CO|now rewrite SO|exact O].
Qed.
Theorem applications k reduct : ProofBinaryCodec.decode p=Some c -> Steps k (subject src) reduct ->
  exists ss out, length ss=k /\ run ss (subject src)=Some reduct /\
    fst (BinaryTransportExecution.BinaryTransportExecution.execute
      (endpoint_cap (L+4) (BinaryTransportBounds.BinaryTransportBounds.code_bound L)) ss src)=Some out /\
    forall n (z : zipper n 0) f u, reduct=plug z (app f u) ->
      exists P, fst (locate (address z) (Place ε out))=Some (Place (scope z ε) P) /\
        application_data n (scope z ε) f u P (L+5)
          (BinaryTransportExecution.BinaryTransportExecution.resource_bound L).
Proof.
  intros HD HS; destruct (occurrences _ _ HD HS) as (ss & out & HL & EX & EO & O).
  exists ss,out; split; [exact HL|split; [exact EX|split; [exact EO|]]].
  intros n z f u EQ; destruct (O _ z _ EQ) as (P & EP & ESub & HP).
  exists P; split; [exact EP|apply application; assumption].
Qed.
End Binary.
End BinaryReductApplicationOrigins.
Print Assumptions BinaryReductApplicationOrigins.profile_cap_tower.
Print Assumptions BinaryReductApplicationOrigins.occurrences.
Print Assumptions BinaryReductApplicationOrigins.application.
Print Assumptions BinaryReductApplicationOrigins.applications.
