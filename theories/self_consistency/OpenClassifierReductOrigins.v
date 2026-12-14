(** A partial worker may start at an open, reconstructed classifier. Its
    counted source reductions and the open binder contexts reached along
    them determine the actual located typing packets and their classifiers. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import Syntax Context AbstractRewriting Reduction.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets CertificateMass
  CertificateRankBounds CertificateSubstitution CertificateClassifierErasure CertificateClassifierGrades
  CertificateHereditaryCache CertificateCacheCorrectness CertificateStructureMass CertificateStructureRanks
  CertificateStructureViews CertificateStructurePaths CertificateStructureResource CertificateSpanBudget
  CertificateSpanPackets CertificateScopedFocus CertificateSkeletonViews CertificateSkeletonEndpointCost
  CertificateTermFocus ScopedTermZipper PositiveNormalizationReductionProfile
  NormalFormPartialCalls PartialWorkerReductOrigins OriginalMemoryWorkerProfile
  OriginalClassifierExposureInitialization OriginalClassifierExposure ElementaryTowerEnvelopes
  CertificateEndpointProfiles CertificateBoundedRewitnessing CertificateEqualityProfiles
  CertificateEqualityExecution CertificateRewitnessing CertificateCacheMass CertificateCacheGrades
  CertificateEqualityOperations CertificateCacheBounds CertificateStructurePackets CertificateClassifierMass
  OriginalNeutralClassifierOrigin BinaryReductClassifierOrigins StructuralCodes ExplicitProofChecker
  ExplicitRuleCodes ExplicitCompilerPayloadCache BinaryTransportExecution ProofBinaryCodec.

Module OpenClassifierReductOrigins.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateSubstitution.CertificateSubstitution CertificateMass.CertificateMass CertificateRankBounds.CertificateRankBounds
  CertificateClassifierErasure.CertificateClassifierErasure CertificateClassifierGrades.CertificateClassifierGrades
  CertificateHereditaryCache.CertificateHereditaryCache CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateStructureMass.CertificateStructureMass CertificateStructureRanks.CertificateStructureRanks
  CertificateStructurePaths.CertificateStructurePaths CertificateSpanBudget.CertificateSpanBudget
  CertificateSpanPackets.CertificateSpanPackets CertificateScopedFocus.CertificateScopedFocus
  CertificateSkeletonViews.CertificateSkeletonViews CertificateSkeletonEndpointCost.CertificateSkeletonEndpointCost
  CertificateTermFocus.CertificateTermFocus ScopedTermZipper.ScopedTermZipper
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  NormalFormPartialCalls.NormalFormPartialCalls PartialWorkerReductOrigins.PartialWorkerReductOrigins
  OriginalClassifierExposureInitialization.OriginalClassifierExposureInitialization
  CertificateRewitnessing.CertificateRewitnessing CertificateBoundedRewitnessing.CertificateBoundedRewitnessing
  CertificateEndpointProfiles.CertificateEndpointProfiles CertificateEqualityOperations.CertificateEqualityOperations.

Definition cached_place x J := match x with Place G p=>
  cached p /\ context_rank G<=J /\ transport_rank p<=J end.

Lemma descend_cache s x y J : cached_place x J -> fst (descend s x)=Some y -> cached_place y J.
Proof.
  destruct x as [n G p]; cbn [cached_place descend fst]; intros [HP [JG JP]]; rewrite head_value.
  pose proof (head_core _ _ (cached_core _ _ HP)) as HC.
  assert (Hhead : transport_rank (head p)<=J).
  { rewrite head_peel; eapply Nat.le_trans; [apply CertificateStructureViews.CertificateStructureViews.peel_rank|exact JP]. }
  destruct (head p); cbn [child]; intro E; try discriminate.
  all: destruct s; injection E as <-; cbn [cached_place core context_rank transport_rank maximum fold_right] in *;
    intuition lia.
Qed.

Lemma locate_cache path : forall x y J, cached_place x J ->
  fst (locate path x)=Some y -> cached_place y J.
Proof.
  induction path as [|s path IH]; intros x y J HC; cbn [locate fst].
  - intro E; injection E as <-; exact HC.
  - destruct (fst (descend s x)) as [z|] eqn:E; cbn [fst]; [|discriminate].
    apply (IH z y J (descend_cache s x z J HC E)).
Qed.

Definition observation {n} (G : Ctx nat n) (F : Certificate n) J X :=
  exists H r (Q : CertificateFor G (type F) (𝓤 r)),
    environment_bounds G H J X /\ context_rank G<=J /\ context_mass G<=X /\
    check G F=true /\ cached F /\ execute F G H=(r,raw Q) /\
    supported F X /\ budget Q X /\ transport_rank F<=J /\ transport_rank (raw Q)<=J /\
    structure_mass F<=X /\ structure_mass (raw Q)<=X.

Lemma observation_at x path n (G : Ctx nat n) (F : Certificate n) J X :
  place_checked x -> cached_place x J -> place_mass x<=X -> place_bounds x X J X ->
  fst (locate path x)=Some (Place G F) -> observation G F J X.
Proof.
  intros CX KX MX BX EL.
  assert (JX : place_rank x<=J).
  { destruct x as [m D p]; destruct KX as [_ [JD JP]]; cbn [place_rank];
      pose proof (literal_bound _ p); lia. }
  destruct (locate_context _ _ _ _ _ _ CX JX MX BX EL) as [BF [H BH]].
  destruct (locate_cache _ _ _ _ KX EL) as [CF [JG JF]].
  pose proof (locate_checked _ _ _ CX EL) as HF.
  change (check G F=true) in HF.
  pose proof (proj1 (proj2 (locate_bounds path x) _ EL)) as MF.
  change (context_mass G+structure_mass F+length path<=place_mass x) in MF.
  pose (FP:= {|raw:=F;raw_checked:=conj HF (conj eq_refl eq_refl)|}:CertificateFor G (subject F) (type F)).
  destruct (CertificateStructureViews.CertificateStructureViews.available_graded_classifier
    _ _ _ _ FP H X J (valid _ _ _ _ BH) CF BF JF) as (r & Q & BQ & _ & MQ & JQ & _ & EQ).
  exists H,r,Q; specialize (EQ G H); change (structure_mass (raw Q)<structure_mass F) in MQ;
    repeat apply conj; try assumption; lia.
Qed.

Definition initial_mass K M := 2^K+M+64.
Definition jump_cap J M :=
  let K:=field_cap J M M in M+path_mass K K (initial_mass K M)+(8*K+1)^K*(M+1).

Theorem reduct m (G : Ctx nat m) C T (P : CertificateFor G C T) H J M k v :
  environment_bounds G H J M -> context_rank G<=J -> context_mass G<=M ->
  cached (raw P) -> budget P M -> transport_rank (raw P)<=J -> structure_mass (raw P)<=M ->
  Steps k C v -> exists Q : CertificateFor G v T,
    forall n (z : zipper n m) t, v=plug z t -> exists F,
      fst (locate (address z) (Place G (raw Q)))=Some (Place (scope z G) F) /\
      subject F=t /\ observation (scope z G) F J (jump_cap J M).
Proof.
  intros EH JG MG CP BP JP MP HS.
  set (K:=field_cap J M M).
  pose proof (packet_fields _ _ _ _ P H J M M EH JG JP MP) as PF.
  destruct (OriginalMemoryWorkerProfile.OriginalMemoryWorkerProfile.packet_profiles _ _ _ _ _ _ _ PF) as [HP _].
  fold K in HP. pose proof (proj1 (HP k v HS)) as HK.
  set (N:=initial_mass K M).
  assert (N0 : 2^K+64<=N) by (unfold N,initial_mass; lia).
  assert (MN : M<=N) by (unfold N,initial_mass; lia).
  destruct (ranked_counted_path _ _ _ _ HS G T P H M N K K J (valid _ _ _ _ EH) CP BP
    ltac:(lia) ltac:(lia) HP N0 JG JP) as (R & Q & JQ & CQ & BQ & BR & MQ).
  assert (inc : path_mass K k N<=path_mass K K N).
  { unfold path_mass; apply Nat.pow_le_mono_r; [lia|apply Nat.pow_le_mono_r; [pose proof (exponent_positive K); lia|exact HK]]. }
  assert (incR : (8*K+1)^k<=(8*K+1)^K) by (apply Nat.pow_le_mono_r; lia).
  set (X:=jump_cap J M).
  assert (XR : R<=X).
  { change (R<=M+path_mass K K N+(8*K+1)^K*(M+1)); nia. }
  assert (XM : M+structure_mass (raw Q)<=X).
  { change (M+structure_mass (raw Q)<=M+path_mass K K N+(8*K+1)^K*(M+1)); lia. }
  assert (BX : place_bounds (Place G (raw Q)) X J X).
  { split; [eapply supported_mono; [exact BQ|exact XR]|].
    exists H; destruct EH as [WG HH GR MD]; constructor; try assumption.
    intro i; specialize (MD i); lia. }
  exists Q; intros n z t E.
  pose proof (proj1 (raw_checked Q)) as HQ.
  assert (W : walk (address z) (subject_node (Place G (raw Q)))=Some (Node (scope z G) t)).
  { cbn [subject_node]; rewrite (proj1 (proj2 (raw_checked Q))),E; apply walk_plug. }
  destruct (occurrence_covered (address z) (Place G (raw Q)) _ HQ W) as (y & EY & EN & _).
  pose (property:=fun node=>match node with Node D s=>exists F,
    fst (locate (address z) (Place G (raw Q)))=Some (Place D F) /\ subject F=s /\ observation D F J X end).
  assert (PC : property (subject_node y)).
  { destruct y as [d D F]; exists F; split; [exact EY|split; [reflexivity|]].
    apply (observation_at (Place G (raw Q)) (address z) d D F J X); [exact HQ|split; [exact CQ|split; assumption]|
      change (context_mass G+structure_mass (raw Q)<=X); lia|exact BX|exact EY]. }
  rewrite EN in PC; exact PC.
Qed.

Theorem partial m (G : Ctx nat m) C T (P : CertificateFor G C T) H J M r d v :
  environment_bounds G H J M -> context_rank G<=J -> context_mass G<=M ->
  cached (raw P) -> budget P M -> transport_rank (raw P)<=J -> structure_mass (raw P)<=M ->
  RTC calls (Replace r C (fun i=>var i)) d -> reduces_to nat (PartialWorkerReductOrigins.PartialWorkerReductOrigins.depth d) (subject_of d) v ->
  exists (z:zipper (PartialWorkerReductOrigins.PartialWorkerReductOrigins.depth d) m) (Q:CertificateFor G (plug z v) T) F,
    reduces_to nat m C (plug z v) /\ fst (locate (address z) (Place G (raw Q)))=Some (Place (scope z G) F) /\
    subject F=v /\ observation (scope z G) F J (jump_cap J M).
Proof.
  intros EH JG MG CP BP JP MP path HR.
  destruct (reachable _ _ _ _ path (initial r m C)) as [z RD].
  assert (RS : reduces_to nat m C (plug z v)) by
    (eapply rtc_trans; [exact RD|apply lift_reduction,HR]).
  destruct (rtc_steps _ _ _ RS) as [k HS].
  destruct (reduct _ _ _ _ P H J M k _ EH JG MG CP BP JP MP HS) as [Q O].
  destruct (O _ z v eq_refl) as [F [EF [SF HF]]].
  exists z,Q,F; auto.
Qed.
(** A bounded equality recoding can be selected for every declaration by the
    executable recoder, including when the context is open. *)
Definition recode {n} J X (p : Certificate n) :=
  match fst (CertificateEqualityExecution.CertificateEqualityExecution.run (endpoint_cap J X) p) with
  | Some q=>q | None=>p end.

Lemma recoded n (G : Ctx nat n) H J X (p : Certificate n) t T :
  environment_bounds G H J X -> context_rank G<=J -> checked G p t T ->
  certificate_rank p<=J -> structure_mass p<=X ->
  checked G (recode J X p) t T /\ certificate_mass (recode J X p)<=full_cap J X /\
  certificate_rank (recode J X p)<=J /\ same_typing n p (recode J X p).
Proof.
  intros [[WG] HH GR MD] JG [HP [ES ET]] JP MP.
  destruct (CertificateEqualityProfiles.CertificateEqualityProfiles.executed_original_certificate
    _ p G H J X WG HP HH JG JP GR MP) as (q & EQ & SQ & HQ & MQ & JQ & _).
  unfold recode; rewrite EQ.
  destruct (CertificateRewitnessing.CertificateRewitnessing.fields _ _ _ SQ) as [EqS EqT].
  split; [split; [exact HQ|split; congruence]|repeat apply conj; assumption].
Qed.

Definition bounded_environment {n} (H : Fin n->result n) J X i :=
  (fst (H i),recode J X (snd (H i))).

Lemma environment_codes n (G : Ctx nat n) H J X : environment_bounds G H J X -> context_rank G<=J ->
  valid_environment G (bounded_environment H J X) /\
  (forall i,result_grade (bounded_environment H J X i)<=J) /\
  forall i,certificate_mass (snd (bounded_environment H J X i))<=full_cap J X.
Proof.
  intros EH JG.
  assert (one : forall i,checked G (recode J X (snd (H i))) (G !! i) (𝓤 (fst (H i))) /\
    certificate_mass (recode J X (snd (H i)))<=full_cap J X /\
    certificate_rank (recode J X (snd (H i)))<=J).
  { intro i; pose proof (grades _ _ _ _ EH i) as Ji; unfold result_grade in Ji.
    destruct (recoded _ G H J X _ _ _ EH JG (valid _ _ _ _ EH i) ltac:(lia)
      (declarations _ _ _ _ EH i)) as (C & M & R & _); auto. }
  split; [intro i; exact (proj1 (one i))|split].
  - intro i; pose proof (grades _ _ _ _ EH i) as Ji; destruct (one i) as [_ [_ Ri]].
    unfold bounded_environment,result_grade in *; cbn [fst snd]; lia.
  - intro i; exact (proj1 (proj2 (one i))).
Qed.

Definition prepared_mass J X := let N:=full_cap J X in
  N*CertificateCacheMass.CertificateCacheMass.cache_coefficient (N+X) N.
Definition repair_cap J X := 2*X+3*X^2+prepared_mass J X+2.

(** The literal classifier in [observation] can lack a hereditary cache.
    Install an original reflexive conversion whose stored classifier has
    bounded equality witnesses and cached typing premises. *)
Theorem repair n (G : Ctx nat n) (F : Certificate n) J X : observation G F J X ->
  exists H r (Q : CertificateFor G (type F) (𝓤 r))
    (FP : CertificateFor G (subject F) (type F)) (P : CertificateFor G (type F) (𝓤 r)),
    environment_bounds G H J X /\ execute F G H=(r,raw Q) /\
    raw P=decorate (recode J X (raw Q)) G (bounded_environment H J X) /\
    raw FP=stamp F (r,raw P) /\ execute (raw FP) G H=(r,raw P) /\
    cached (raw FP) /\ cached (raw P) /\ budget FP (repair_cap J X) /\ budget P (repair_cap J X) /\
    transport_rank (raw FP)<=J+2 /\ transport_rank (raw P)<=J+2 /\
    structure_mass (raw FP)<=repair_cap J X /\ structure_mass (raw P)<=repair_cap J X.
Proof.
  intros (H & r & Q & EH & JG & MG & HF & CF & EF & BF & BQ & JF & JQ & MF & MQ).
  pose proof (recoded _ G H J X _ _ _ EH JG (raw_checked Q)
    (Nat.le_trans _ _ _ (literal_bound _ _) JQ) MQ) as [Cq [Mq [Jq Sq]]].
  destruct (environment_codes _ _ _ _ _ EH JG) as [HH [GR MD]].
  set (K:=bounded_environment H J X).
  set (q:=recode J X (raw Q)).
  set (p:=decorate q G K).
  pose proof (decorated_checked _ G q _ _ K Cq HH) as HP.
  pose (P:={|raw:=p;raw_checked:=HP|}:CertificateFor G (type F) (𝓤 r)).
  pose (FP:={|raw:=stamp F (r,p);raw_checked:=conj (stamp_checked _ G F (r,p) HF HP) (conj eq_refl eq_refl)|}:
    CertificateFor G (subject F) (type F)).
  assert (Mp : certificate_mass p<=prepared_mass J X).
  { unfold prepared_mass,p.
    eapply Nat.le_trans; [apply (CertificateCacheMass.CertificateCacheMass.decorated_mass _ q G K
      (full_cap J X+X) (full_cap J X))|].
    - fold q in Mq; lia.
    - intro i; specialize (MD i); fold K in MD; lia.
    - pose proof (OriginalNeutralClassifierOrigin.OriginalNeutralClassifierOrigin.height_mass _ q);
        fold q in Mq; lia.
    - apply Nat.mul_le_mono_r,Mq. }
  assert (Jp : certificate_rank p<=S J) by
    (apply CertificateCacheGrades.CertificateCacheGrades.decorated_rank; assumption).
  assert (Tp : transport_rank p<=J+2) by (pose proof (allowance_bound _ p); lia).
  assert (Sp : structure_mass p<=prepared_mass J X) by (pose proof (full_mass _ p); lia).
  assert (Sp' : structure_mass (stamp F (r,p))<=repair_cap J X).
  { pose proof (CertificateStructurePackets.CertificateStructurePackets.subject_mass _ F).
    pose proof (CertificateStructurePackets.CertificateStructurePackets.type_mass _ F).
    assert (structure_mass F^2<=X^2) by (apply Nat.pow_le_mono_l,MF).
    unfold repair_cap; cbn [stamp structure_mass fst snd]; lia. }
  assert (Jstamp : transport_rank (stamp F (r,p))<=J+2).
  { pose proof (CertificateStructureRanks.CertificateStructureRanks.subject_rank _ F).
    pose proof (CertificateStructureRanks.CertificateStructureRanks.type_rank _ F).
    pose proof (packet_type_rank _ _ _ _ Q) as RQ.
    cbn [stamp transport_rank equality_rank maxRankLiteral maximum fold_right fst snd] in RQ|-*; lia. }
  assert (YP : supported p (repair_cap J X)).
  { eapply supported_mono; [apply (checked_supported _ p G (proj1 HP))|].
    pose proof (BinaryReductClassifierOrigins.BinaryReductClassifierOrigins.span_mass _ p).
    unfold repair_cap; lia. }
  assert (YF : supported F (repair_cap J X)) by (eapply supported_mono; [exact BF|unfold repair_cap; lia]).
  exists H,r,Q,FP,P; split; [exact EH|split; [exact EF|]].
  split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
  split; [apply stamp_cached,cached_core,CF|split; [apply decorated|]].
  split; [apply CertificateCacheBounds.CertificateCacheBounds.stamp_supported; assumption|split; [exact YP|]].
  split; [exact Jstamp|split; [exact Tp|split; [exact Sp'|]]].
  change (structure_mass p<=repair_cap J X); unfold repair_cap; lia.
Qed.

Section Arithmetic.
Import ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Lemma elementary_fields e h v d : (forall i,v i<=tower h 2) ->
  constants e<=64 -> depth e<=d -> d<=64 ->
  value e v<=tower (h+3*d+3) 2.
Proof.
  intros HV HC HD Hsmall.
  pose proof (expression_bound e h 64 v
    ltac:(intro i; eapply Nat.le_trans; [apply HV|apply tower_monotone; lia]) HC) as HE.
  eapply Nat.le_trans; [exact HE|].
  eapply Nat.le_trans; [apply (envelope_mono h 64 (depth e) d HD)|].
  rewrite (tower_composition (h+3*d) 3 2); apply tower_monotone.
  change (64+d<=2^16); eapply Nat.le_trans with (m:=2^7);
    [change (64+d<=128); lia|apply Nat.pow_le_mono_r; lia].
Qed.

Theorem jump_tower J M h : M<=tower h 2 -> jump_cap J M<=tower (h+J+53) 2.
Proof.
  intro HM; set (m:=Input 0); set (k:=Input 1).
  pose (base:=Sum (Sum (Power (Constant 2) k) m) (Constant 64)).
  pose (expo:=Product (Constant 41) (Power (Constant 5) (Product (Constant 2) k))).
  pose (path:=Power base (Power expo k)).
  pose (span:=Product (Power (Sum (Product (Constant 8) k) (Constant 1)) k) (Sum m (Constant 1))).
  pose (e:=Sum (Sum m path) span).
  set (v:=fun i=>match i with 0=>M|_=>field_cap J M M end).
  assert (HV : forall i,v i<=tower (h+J+26) 2).
  { intros [|i]; unfold v; [eapply Nat.le_trans; [exact HM|apply tower_height_monotone; lia]|
      apply field_cap_tower; exact HM]. }
  pose proof (elementary_fields e (h+J+26) v 8 HV
    ltac:(unfold e,m,k,base,expo,path,span; vm_compute; lia)
    ltac:(unfold e,m,k,base,expo,path,span; vm_compute; lia) ltac:(lia)) as HE.
  change (jump_cap J M<=tower (h+J+26+3*8+3) 2) in HE.
  replace (h+J+53) with (h+J+26+3*8+3) by lia; exact HE.
Qed.

Theorem repair_tower J X h : X<=tower h 2 -> repair_cap J X<=tower (h+J+66) 2.
Proof.
  intro HX; set (x:=Input 0); set (ep:=Input 1).
  pose (base:=Sum (Product (Constant 2) (Power x (Constant 2))) (Constant 2)).
  pose proof (elementary_fields base h (fun _=>X) 3 ltac:(intro; exact HX)
    ltac:(unfold base,x; vm_compute; lia) ltac:(unfold base,x; vm_compute; lia) ltac:(lia)) as HB.
  change (2*X^2+2<=tower (h+3*3+3) 2) in HB.
  replace (h+3*3+3) with (h+12) in HB by lia.
  assert (EP : endpoint_cap J X<=tower (h+J+15) 2).
  { unfold endpoint_cap; eapply Nat.le_trans; [apply tower_monotone; exact HB|].
    rewrite <-tower_composition; replace (h+J+15) with (J+3+(h+12)) by lia; reflexivity. }
  pose (eqcap:=Sum (Constant 2) (Product (Product (Constant 2) (Sum ep (Constant 1))) (Sum ep (Constant 2)))).
  pose (full:=Product x (Sum eqcap (Constant 1))).
  pose (m:=Sum full x).
  pose (env:=Power (Sum (Product (Constant 2) m) (Constant 4)) (Power (Constant 3) full)).
  pose (coeff:=Sum env (Product (Constant 10) (Power (Sum m (Constant 1)) (Constant 2)))).
  pose (e:=Sum (Sum (Sum (Product (Constant 2) x) (Product (Constant 3) (Power x (Constant 2))))
    (Product full coeff)) (Constant 2)).
  set (v:=fun i=>match i with 0=>X|_=>endpoint_cap J X end).
  assert (HV : forall i,v i<=tower (h+J+15) 2).
  { intros [|i]; unfold v; [eapply Nat.le_trans; [exact HX|apply tower_height_monotone; lia]|exact EP]. }
  pose proof (elementary_fields e (h+J+15) v 16 HV
    ltac:(unfold e,coeff,env,m,full,eqcap,ep,x; vm_compute; lia)
    ltac:(unfold e,coeff,env,m,full,eqcap,ep,x; vm_compute; lia) ltac:(lia)) as HE.
  change (repair_cap J X<=tower (h+J+15+3*16+3) 2) in HE.
  replace (h+J+66) with (h+J+15+3*16+3) by lia; exact HE.
Qed.
End Arithmetic.
Section Binary.
Variable c : StructuralCodes.code.
Variable HC : ExplicitProofChecker.ExplicitProofChecker.check c=true.
Variables t A : Term nat 0.
Variable E : ExplicitProofChecker.ExplicitProofChecker.claim c=
  ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment
    (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Let src:=ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache.ready_translation c HC t A E.
Variable p : nat.
Let L:=ProofBinaryCodec.bitlength p.
Let J:=L+5.
Let M:=BinaryTransportExecution.BinaryTransportExecution.resource_bound L.
Let X:=jump_cap J M.

(** The second worker starts on the literal type of the first observed
    packet F. Its starting classifier P is exactly what F computes.
    The scoped certificate at the inner observation computes Q itself. *)
Theorem binary_hidden_restart fuel d v : ProofBinaryCodec.decode p=Some c ->
  RTC calls (Replace fuel (subject src) (fun i=>var i)) d ->
  reduces_to nat (PartialWorkerReductOrigins.PartialWorkerReductOrigins.depth d) (subject_of d) v ->
  exists (z:zipper (PartialWorkerReductOrigins.PartialWorkerReductOrigins.depth d) 0) out F H a
    (P:CertificateFor (scope z ε) (type F) (𝓤 a)),
    reduces_to nat 0 (subject src) (plug z v) /\
    fst (locate (address z) (Place ε out))=Some (Place (scope z ε) F) /\ subject F=v /\
    check (scope z ε) F=true /\ execute F (scope z ε) H=(a,raw P) /\
    check (scope z ε) (raw P)=true /\ subject (raw P)=type F /\ cached (raw P) /\
    forall fuel' d' w, RTC calls (Replace fuel' (type F) (fun i=>var i)) d' ->
      reduces_to nat (PartialWorkerReductOrigins.PartialWorkerReductOrigins.depth d') (subject_of d') w ->
      exists (z':zipper (PartialWorkerReductOrigins.PartialWorkerReductOrigins.depth d')
        (PartialWorkerReductOrigins.PartialWorkerReductOrigins.depth d))
        (P':CertificateFor (scope z ε) (plug z' w) (𝓤 a)) F' H' b
        (Q:CertificateFor (scope z' (scope z ε)) (type F') (𝓤 b)),
        let G':=scope z' (scope z ε) in
        reduces_to nat _ (type F) (plug z' w) /\
        fst (locate (address z') (Place (scope z ε) (raw P')))=Some (Place G' F') /\
        subject F'=w /\ check G' F'=true /\ execute F' G' H'=(b,raw Q) /\ check G' (raw Q)=true /\
        environment_bounds G' H' J X /\ context_rank G'<=J /\ context_mass G'<=X /\ cached F' /\
        supported F' X /\ budget Q X /\ transport_rank F'<=J /\ transport_rank (raw Q)<=J /\
        structure_mass F'<=X /\ structure_mass (raw Q)<=X.
Proof.
  intros HD path HR.
  destruct (input_origin c HC t A E p _ d v HD (initial fuel 0 (subject src)) path HR)
    as (z & out & F & RD & EL & ES & H & a & P & EH & CF & _ & EF & CP & _ & BP & JG & _ & JP & _ & MP).
  exists z,out,F,H,a,P.
  split; [exact RD|split; [exact EL|split; [exact ES|split; [exact CF|split; [exact EF|]]]]].
  split; [exact (proj1 (raw_checked P))|split; [exact (proj1 (proj2 (raw_checked P)))|split; [exact CP|]]].
  intros fuel' d' w path' HR'.
  change (context_mass (scope z ε)+structure_mass (raw P)<=M) in MP.
  destruct (partial _ _ _ _ P H J M fuel' d' w EH JG ltac:(lia) CP BP JP ltac:(lia) path' HR')
    as (z' & P' & F' & RD' & EL' & ES' & H' & b & Q & EH' & JG' & MG' & CF' & KF' & EF' & BF'
      & BQ & JF' & JQ & MF' & MQ).
  exists z',P',F',H',b,Q; cbn zeta.
  repeat apply conj; try assumption; exact (proj1 (raw_checked Q)).
Qed.
End Binary.
End OpenClassifierReductOrigins.
Print Assumptions OpenClassifierReductOrigins.reduct.
Print Assumptions OpenClassifierReductOrigins.partial.
Print Assumptions OpenClassifierReductOrigins.repair.
Print Assumptions OpenClassifierReductOrigins.jump_tower.
Print Assumptions OpenClassifierReductOrigins.repair_tower.
Print Assumptions OpenClassifierReductOrigins.binary_hidden_restart.
