(** Original certificate origins for simultaneous substitution and its
    readbacks.  Raw substitution preserves both checked packets, including
    the classifier. Original reduction then types both readback results.
    The bounds apply to each use of these native constructors. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Confluence.
From PTSrk.NormalizationComplexity Require Import Rank Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificatePackets CertificateMass CertificateEqualityOperations
  CertificateSpanBudget CertificateSpanPackets CertificateParallelSpans CertificateRankBounds
  CertificateHereditaryCache CertificateStructureMass CertificateStructurePackets
  CertificateStructureRanks CertificateClassifierErasure CertificateCacheCorrectness
  CertificateConvertedBetaMemory CertificateStructureViews CertificatePayloadCache
  OriginalMemoryWorkerProfile OriginalClassifierExposureInitialization AlternatingClassifierExposure
  CertificateStructurePaths CertificateProfileEquality CertificateConversionBounds
  PositiveNormalizationReductionProfile OriginalApplicationWorkerOrigins
  PositiveNormalizationReadback NormalTypeSubstitutionReadback ElementaryTowerEnvelopes.

Module OriginalWorkerSubstitutionOrigins.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificateEqualityOperations.CertificateEqualityOperations
  CertificateSpanBudget.CertificateSpanBudget CertificateSpanPackets.CertificateSpanPackets
  CertificateParallelSpans.CertificateParallelSpans CertificateRankBounds.CertificateRankBounds
  CertificateHereditaryCache.CertificateHereditaryCache CertificateStructureMass.CertificateStructureMass
  CertificateStructurePackets.CertificateStructurePackets CertificateStructureRanks.CertificateStructureRanks
  CertificateClassifierErasure.CertificateClassifierErasure CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateConvertedBetaMemory.CertificateConvertedBetaMemory CertificatePayloadCache.CertificatePayloadCache
  OriginalMemoryWorkerProfile.OriginalMemoryWorkerProfile
  OriginalClassifierExposureInitialization.OriginalClassifierExposureInitialization
  AlternatingClassifierExposure.AlternatingClassifierExposure
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  CertificateStructurePaths.CertificateStructurePaths.

Record images {n m} (G : Ctx nat n) (D : Ctx nat m) s qs J I : Prop := {
  image_typing : @certificate_substitution n m G D s qs;
  image_core : forall i, core (qs i);
  image_spans : forall i, supported (qs i) I;
  image_grades : forall i, transport_rank (qs i)<=J;
  image_sizes : forall i, structure_mass (qs i)<=I
}.

Lemma image_subject n m G D s qs J I (E : @images n m G D s qs J I) :
  forall i, nodes (s i)<=I /\ maxRankLiteral (s i)<=J.
Proof.
  intro i; destruct E as [ET EC EB ER EM].
  pose proof (proj1 (proj2 (ET i))) as T.
  pose proof (CertificateStructurePackets.subject_mass _ (qs i)) as B.
  pose proof (CertificateStructureRanks.subject_rank _ (qs i)) as R.
  rewrite T in B,R; split; [eapply Nat.le_trans; [exact B|apply EM]|eapply Nat.le_trans; [exact R|apply ER]].
Qed.

Lemma packet_image_environment n m G D s J I (us : forall i, @CertificateFor m D (s i) (replace s (@index nat n G i))) :
  (forall i, core (raw (us i))) -> (forall i, budget (us i) I) ->
  (forall i, transport_rank (raw (us i))<=J) -> (forall i,structure_mass (raw (us i))<=I) ->
  images G D s (fun i=>raw (us i)) J I.
Proof. intros; constructor; try assumption; intro i; apply raw_checked. Qed.

(** This is the literal lifted substitution used by replace_certificate under
    both product and lambda binders. The fresh image has its actual shifted
    declaration, and old images use ordinary original certificate weakening. *)
Theorem lifted_images n m (G : Ctx nat n) (D : Ctx nat m) s qs J I A :
  images G D s qs J I -> maxRankLiteral A<=J ->
  images (G & A) (D & replace s A) (transpose s) (lift_certificates s qs A)
    J (I+1+nodes A*(S I)).
Proof.
  intros E RA; pose proof (image_subject _ _ _ _ _ _ _ _ E) as SI.
  destruct E as [ET EC EB ER EM]. constructor.
  - apply certificate_substitution_lift, ET.
  - apply lifted_core, EC.
  - intro i; eapply supported_mono; [apply lifted_supported, EB|lia].
  - apply lift_transport_ranks; [intro i; apply (proj2 (SI i))|exact ER|exact RA].
  - apply lift_structure; [lia|intro i; pose proof (proj1 (SI i)); lia|exact EM].
Qed.

Definition replacement {n m G} {D : Ctx nat m} {t T} (P : @CertificateFor n G t T)
    {s qs} (ET : certificate_substitution G D s qs) : CertificateFor D (replace s t) (replace s T).
Proof.
  refine {|raw:=replace_certificate (raw P) s qs|}.
  destruct (raw_checked P) as [HC [ES EM]].
  pose proof (replace_certificate_checked _ (raw P) _ _ _ _ _ HC ET) as W.
  now rewrite ES, EM in W.
Defined.

(** For a source with an outer cache, classification commutes literally
    with certificate substitution, including the retained classifier proof. *)
Lemma cached_classification n (p : Certificate n) m (s : Fin n -> Term nat m) qs G H D HD :
  cached p -> execute (replace_certificate p s qs) D HD =
    (fst (execute p G H), replace_certificate (snd (execute p G H)) s qs).
Proof. destruct p; cbn [cached]; try contradiction; reflexivity. Qed.

Definition substitution_size S0 I := S0 * (I+2+(S I)*S0).

Lemma replacement_bounds n m G D s qs J I (E : @images n m G D s qs J I)
    t T (P : CertificateFor G t T) S0 :
  budget P S0 -> transport_rank (raw P)<=J -> structure_mass (raw P)<=S0 ->
  let Q:=replacement P (image_typing _ _ _ _ _ _ E) in
  budget Q (S0+I) /\ transport_rank (raw Q)<=J /\ structure_mass (raw Q)<=substitution_size S0 I.
Proof.
  intros BP JP MP; cbn zeta. pose proof (image_subject _ _ _ _ _ _ _ _ E) as SI.
  destruct E as [ET EC EB ER EM]; cbn [replacement raw]; split.
  - apply replaced_supported; assumption.
  - split; [apply transport_replace; [exact JP|intro i; apply (proj2 (SI i))|exact ER]|].
    eapply Nat.le_trans; [apply (structure_replace _ _ _ _ _ (S I) I);
      [lia|intro i; pose proof (proj1 (SI i)); lia|exact EM]|].
    unfold substitution_size; nia.
Qed.

Definition pair_size S0 I := S0 + I + 1 + 5*substitution_size S0 I.

(** A previously carried function certificate can have only a core cache.
    A reflexive ORIGINAL conversion retains the substituted classifier as its
    executable classifier, even when the source function is a bare variable. *)
Theorem substituted_origins n m (G : Ctx nat n) (D : Ctx nat m) s qs J I H K t T X :
  images G D s qs J I -> carries G H J t T X ->
  environment_bounds D K J I -> context_rank D<=J ->
  let Z:=pair_size X I in
  exists r (F : CertificateFor D (replace s t) (replace s T))
    (Q : CertificateFor D (replace s T) (𝓤 r)),
    execute (raw F) D K=(r,raw Q) /\ cached (raw F) /\ cached (raw Q) /\
    budget F Z /\ budget Q Z /\ transport_rank (raw F)<=J /\ transport_rank (raw Q)<=J /\
    structure_mass (raw F)<=Z /\ structure_mass (raw Q)<=Z /\
    profiled (retained (raw F) (memories K)) (field_cap J I Z) /\
    profiled (retained (raw Q) (memories K)) (field_cap J I Z).
Proof.
  intros E [r [F [Q [EF [CF [CQ [BF [BQ [JF [JQ [MF MQ]]]]]]]]]]] env JD Z.
  pose (ET:=image_typing _ _ _ _ _ _ E).
  pose (F':=replacement F ET). pose (Q':=replacement Q ET).
  destruct (replacement_bounds _ _ _ _ _ _ _ _ E _ _ F X BF JF MF) as [BF' [JF' MF']].
  destruct (replacement_bounds _ _ _ _ _ _ _ _ E _ _ Q X BQ JQ MQ) as [BQ' [JQ' MQ']].
  fold ET F' in BF',JF',MF'; fold ET Q' in BQ',JQ',MQ'.
  assert (W : witnessed (Refl (replace s T)) (replace s T) (replace s T)) by (repeat split;reflexivity).
  pose (F'' := conversion_certificate F' Q' (Refl (replace s T)) W).
  assert (cachedQ : cached (raw Q')) by
    (apply replacement_cached; [exact CQ|exact (image_core _ _ _ _ _ _ E)]).
  assert (coreF : cached (raw F'')).
  { change (core (replace_certificate (raw F) s qs)).
    apply (proj1 (replaced_cache _ _ _ _ _ (image_core _ _ _ _ _ _ E))), CF. }
  assert (SF : budget F'' Z).
  { unfold F''; eapply budget_mono; [apply conversion_budget with (k:=0);
      [exact BF'|exact BQ'|apply span_reflexive]|]. unfold Z,pair_size; lia. }
  assert (SQ : budget Q' Z) by (eapply budget_mono; [exact BQ'|unfold Z,pair_size;lia]).
  assert (RF : transport_rank (raw F'')<=J).
  { unfold F''; apply conversion_rank; [exact JF'|exact JQ'|].
    cbn [equality_rank]; eapply Nat.le_trans; [apply (packet_subject_rank _ _ _ _ Q')|exact JQ']. }
  assert (MZ : structure_mass (raw F'')<=Z).
  { pose proof (typed_subject_mass _ _ _ _ F') as BT.
    pose proof (typed_subject_mass _ _ _ _ Q') as BA.
    change (1+nodes (replace s t)+nodes (replace s T)+nodes (replace s T)+
      structure_mass (raw F')+structure_mass (raw Q')<=Z).
    unfold Z,pair_size; lia. }
  assert (MZQ : structure_mass (raw Q')<=Z) by (unfold Z,pair_size; lia).
  exists r,F'',Q'; split; [reflexivity|]. split; [exact coreF|].
  split; [exact cachedQ|]. split; [exact SF|]. split; [exact SQ|].
  split; [exact RF|]. split; [exact JQ'|]. split; [exact MZ|]. split; [exact MZQ|].
  split; eapply packet_fields; eassumption.
Qed.

(** Exact single substitution at a beta reset. The successor images are
    the variable certificates of D and their sizes follow from D itself. *)
Theorem single_images n (D : Ctx nat n) u A (U : CertificateFor D u A) J I :
  core (raw U) -> budget U I -> transport_rank (raw U)<=J -> structure_mass (raw U)<=I ->
  context_rank D<=J -> context_mass D<I ->
  images (D&A) D (fin_match u (fun i=>var i))
    (fin_match (raw U) (fun i=>raw (variable_certificate D i))) J I.
Proof.
  intros CU BU JU MU JD MD; constructor.
  - intro i; dependent elimination i as [fzero|fsucc i].
    + change (checked D (raw U) u (subst (shift A) u)).
      replace (subst (shift A) u) with A by syntax_simp; apply raw_checked.
    + change (checked D (raw (variable_certificate D i)) (var i) (subst (shift (D!!i)) u)).
      replace (subst (shift (D!!i)) u) with (D!!i) by syntax_simp; apply raw_checked.
  - intro i; dependent elimination i; [exact CU|constructor].
  - intro i; dependent elimination i; [exact BU|constructor].
  - intro i; dependent elimination i as [fzero|fsucc i]; [exact JU|].
    eapply Nat.le_trans; [apply lookup_rank|exact JD].
  - intro i; dependent elimination i as [fzero|fsucc i]; [exact MU|].
    change (S(nodes (D!!i))<=I); pose proof (lookup_nodes _ D i); lia.
Qed.

Lemma counted_span n k (t u : Term nat n) : Steps k t u -> span k t u.
Proof.
  intro E; exists u; split; [|apply path_reflexive].
  induction E as [t|k t w v edge rest ih].
  - apply CertificateConversionBounds.path_zero.
  - eapply CertificateConversionBounds.path_next; [exact (Confluence.step_par_step _ _ edge)|exact ih].
Qed.

Definition path_seed B X C := 2^B+64+X+C.
Definition path_structure B X C := path_mass B B (path_seed B X C).
Definition path_span B X := (8*B+1)^B*(X+1).
Definition output_size B X C := 1+3*B + 2*path_structure B X C + path_span B X+B.

Lemma transport n (D : Ctx nat n) t T v (P : CertificateFor D t T) K J X B k :
  valid_environment D K -> context_rank D<=J -> cached (raw P) -> budget P X ->
  transport_rank (raw P)<=J -> structure_mass (raw P)<=X -> Profile t B B -> Steps k t v ->
  exists S0 (Q:CertificateFor D v T), cached (raw Q) /\ budget Q S0 /\
    transport_rank (raw Q)<=J /\ S0<=path_span B X /\
    structure_mass (raw Q)<=path_structure B X (context_mass D).
Proof.
  intros VH JD CP BP JP MP profile steps. pose proof (proj1 (profile _ _ steps)) as kB.
  destruct (ranked_counted_path _ _ _ _ steps _ _ P K X (path_seed B X (context_mass D)) B B J
    VH CP BP ltac:(unfold path_seed; lia) ltac:(unfold path_seed; lia) profile
    ltac:(unfold path_seed;lia) JD JP) as [S0 [Q [JQ [CQ [BQ [SQ MQ]]]]]].
  exists S0,Q; split; [exact CQ|]. split; [exact BQ|]. split; [exact JQ|]. split.
  - unfold path_span; eapply Nat.le_trans; [|apply Nat.mul_le_mono_r, Nat.pow_le_mono_r; [lia|exact kB]]; lia.
  - unfold path_structure; eapply Nat.le_trans; [exact MQ|]. unfold path_mass.
    apply Nat.pow_le_mono_r; [unfold path_seed;lia|].
    apply Nat.pow_le_mono_r; [pose proof (exponent_positive B);lia|exact kB].
Qed.

(** Both readbacks are constructed from the raw profiles. The final checked
    conversion uses a counted original witness for the actual type read. *)
Theorem normalized_origins n m (G : Ctx nat n) (D : Ctx nat m) s qs J I H K t T X :
  images G D s qs J I -> carries G H J t T X ->
  environment_bounds D K J I -> context_rank D<=J ->
  let Z:=pair_size X I in let B:=field_cap J I Z in
  exists v V dv dV,
    OriginalApplicationWorkerOrigins.bounded_read B (replace s t) v dv /\
    OriginalApplicationWorkerOrigins.bounded_read B (replace s T) V dV /\
    carries D K J v V (output_size B Z (context_mass D)).
Proof.
  intros E start env JD Z B.
  destruct (substituted_origins _ _ _ _ _ _ _ _ _ _ _ _ _ E start env JD)
    as [r [F [Q [EX [CF [CQ [BF [BQ [JF [JQ [MF [MQ [PF PQ]]]]]]]]]]]]].
  fold Z in BF,BQ,MF,MQ,PF,PQ. fold B in PF,PQ.
  destruct (packet_profiles _ _ _ _ F _ _ PF) as [PT PA].
  destruct (OriginalApplicationWorkerOrigins.construct_read _ _ _ PT)
    as [v [dv RT]].
  destruct (OriginalApplicationWorkerOrigins.construct_read _ _ _ PA)
    as [V [dV RA]].
  exists v,V,dv,dV; split; [exact RT|]; split; [exact RA|].
  destruct (rtc_steps _ _ _ (NormalTypeSubstitutionReadback.readback_reduces _ _ _ _
    (OriginalApplicationWorkerOrigins.read_result _ _ _ _ RT))) as [kt ST].
  destruct (rtc_steps _ _ _ (NormalTypeSubstitutionReadback.readback_reduces _ _ _ _
    (OriginalApplicationWorkerOrigins.read_result _ _ _ _ RA))) as [ka SA].
  pose proof (valid _ _ _ _ env) as HH.
  destruct (transport _ _ _ _ _ F K J Z B kt HH JD CF BF JF MF PT ST)
    as [Sv [Fv [CFv [BFv [JFv [SFv MFv]]]]]].
  destruct (transport _ _ _ _ _ Q K J Z B ka HH JD CQ BQ JQ MQ PA SA)
    as [SV [QV [CQV [BQV [JQV [SQV MQV]]]]]].
  destruct (CertificateProfileEquality.counted_witness _ _ _ _ SA B B J PA
    (Nat.le_trans _ _ _ (packet_subject_rank _ _ _ _ Q) JQ)) as [e [HE [Me Je]]].
  pose (final:=conversion_certificate Fv QV e HE).
  pose proof (PT _ _ ST) as [ktB Mv]. pose proof (PA _ _ SA) as [kaB MV].
  pose proof (profile_nodes _ _ _ _ PA) as MA.
  exists r,final,QV. split; [reflexivity|]. split; [exact (cached_core _ _ CFv)|].
  split; [exact CQV|]. split.
  - eapply budget_mono; [apply conversion_budget; [exact BFv|exact BQV|apply counted_span, SA]|].
    unfold output_size; lia.
  - split; [eapply budget_mono; [exact BQV|unfold output_size;lia]|].
    split; [apply conversion_rank; assumption|]. split; [exact JQV|]. split.
    + change (1+nodes v+nodes (replace s T)+nodes V+structure_mass (raw Fv)+structure_mass (raw QV)
        <=output_size B Z (context_mass D)); unfold output_size; lia.
    + unfold output_size; lia.
Qed.

Definition binder_size C B X := (C+B+2)*(2*C+7*B+X+15)+X+B.

(** Reinterpret each original variable in the context with the actual
    normalized declaration. At zero, binder_certificate inserts the
    transported symmetry witness; successor variables retain their lookups. *)
Definition binder_image {n G A A' a} (PA : @CertificateFor n G A (𝓤 a)) e
    (W : witnessed e A A') i :=
  raw (binder_certificate PA e W (variable_certificate (G&A) i)).

Lemma binder_images n G A A' a (PA : @CertificateFor n G A (𝓤 a)) e
    (W : witnessed e A A') J X B k :
  budget PA X -> transport_rank (raw PA)<=J -> structure_mass (raw PA)<=X ->
  context_rank G<=J -> equality_rank e<=J -> k<=B -> span k A A' ->
  nodes A<=B -> nodes A'<=B ->
  images (G&A) (G&A') (fun i=>var i) (binder_image PA e W) J (binder_size (context_mass G) B X).
Proof.
  intros BPA JPA MPA JG Je kb sp MA MA'.
  pose proof (packet_type_rank _ _ _ _ PA) as ar. cbn [maxRankLiteral] in ar.
  pose proof (packet_subject_rank _ _ _ _ PA) as JA.
  constructor.
  - intro i; rewrite replace_var; apply raw_checked.
  - intro i; dependent elimination i; constructor.
  - intro i; unfold binder_image; change (budget (binder_certificate PA e W (variable_certificate (G&A) i)) (binder_size (context_mass G) B X)).
    eapply budget_mono; [apply binder_budget with (R:=0) (Q:=X) (k:=k); [constructor|exact BPA|exact sp]|].
    unfold binder_size; lia.
  - intro i; unfold binder_image; apply binder_packet_rank; try assumption; try lia.
    change (maxRankLiteral ((G&A)!!i)<=J). pose proof (lookup_rank _ (G&A) i); cbn [context_rank] in H; lia.
  - intro i; unfold binder_image; eapply Nat.le_trans; [apply binder_packet_mass|].
    change (S(nodes ((G&A)!!i)) * (context_mass G+3*nodes A+3*nodes A'+structure_mass (raw PA)+12+
      S(nodes ((G&A)!!i))) <= binder_size (context_mass G) B X).
    pose proof (lookup_nodes _ (G&A) i) as L. cbn [context_mass] in L.
    unfold binder_size. eapply Nat.le_trans with (m:=(context_mass G+B+2)*(2*context_mass G+7*B+X+15)).
    + apply Nat.mul_le_mono; lia.
    + lia.
Qed.

Definition rebind_size C B X := X+binder_size C B X+path_structure B X C.

(** The declaration readback carried by the worker determines the new
    context literally. Its classifier and every identity-substitution
    image are constructed at the same original rank. *)
Theorem normalized_declaration n (G : Ctx nat n) A A' a (PA : CertificateFor G A (𝓤 a)) H J X d :
  environment_bounds G H J X -> context_rank G<=J -> cached (raw PA) -> budget PA X ->
  transport_rank (raw PA)<=J -> structure_mass (raw PA)<=X ->
  let B:=field_cap J X X in
  OriginalApplicationWorkerOrigins.bounded_read B A A' d ->
  let Y:=rebind_size (context_mass G) B X in
  exists (PV : CertificateFor G A' (𝓤 a)) qs,
    environment_bounds (G&A') (extend H a (raw PV)) J Y /\ context_rank (G&A')<=J /\
    images (G&A) (G&A') (fun i=>var i) qs J Y.
Proof.
  intros env JG CP BP JP MP B rd Y.
  pose proof (packet_fields _ _ _ _ PA _ _ _ _ env JG JP MP) as fields.
  destruct (packet_profiles _ _ _ _ PA _ _ fields) as [profile _]. fold B in profile.
  destruct (rtc_steps _ _ _ (NormalTypeSubstitutionReadback.readback_reduces _ _ _ _
    (OriginalApplicationWorkerOrigins.read_result _ _ _ _ rd))) as [k st].
  destruct (transport _ _ _ _ _ PA H J X B k (valid _ _ _ _ env) JG CP BP JP MP profile st)
    as [R [PV [CV [BV [JV [SR MV]]]]]].
  destruct (CertificateProfileEquality.counted_witness _ _ _ _ st B B J profile
    (Nat.le_trans _ _ _ (packet_subject_rank _ _ _ _ PA) JP)) as [e [W [Me Je]]].
  pose proof (profile _ _ st) as [kB MA']. pose proof (profile_nodes _ _ _ _ profile) as MA.
  pose proof (binder_images _ _ _ _ _ PA e W J X B k BP JP MP JG Je kB
    (counted_span _ _ _ _ st) MA MA') as EI.
  destruct (product_context _ _ _ _ _ _ _ PV _ env JG JV MV) as [JG' env'].
  exists PV,(binder_image PA e W); split.
  - destruct env' as [wf ok grades masses]; constructor; try assumption.
    intro i; specialize (masses i); unfold Y,rebind_size; lia.
  - split; [exact JG'|]. destruct EI as [ET EC EB ER EM]; constructor; try assumption.
    + intro i; eapply supported_mono; [apply EB|unfold Y,rebind_size;lia].
    + intro i; specialize (EM i); unfold Y,rebind_size; lia.
Qed.

Import ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Local Lemma cost_tower e h v d : (forall i,v i<=tower h 2) ->
  constants e<=64 -> depth e<=d -> d<=12 -> value e v<=tower (h+3*d+3) 2.
Proof.
  intros hv hc hd dd. eapply Nat.le_trans; [apply (expression_bound e h 64 v);
    [intro i; eapply Nat.le_trans; [apply hv|apply tower_monotone;lia]|exact hc]|].
  rewrite (tower_composition (h+3*d) 3 2).
  eapply Nat.le_trans with (m:=tower (h+3*d) (64+depth e)).
  - apply tower_height_monotone; lia.
  - apply tower_monotone. change (64+depth e<=2^16). eapply Nat.le_trans with (m:=2^7); [change (64+depth e<=128);lia|apply Nat.pow_le_mono_r;lia].
Qed.

Local Definition pair_expr x i :=
  Sum (Sum (Sum x i) (Constant 1))
    (Product (Constant 5) (Product x (Sum (Sum i (Constant 2)) (Product (Sum (Constant 1) i) x)))).

Local Definition transport_expr b x c :=
  Power (Sum (Sum (Sum (Power (Constant 2) b) (Constant 64)) x) c)
    (Power (Product (Constant 41) (Power (Constant 5) (Product (Constant 2) b))) b).

Local Definition output_expr b x c :=
  Sum (Sum (Sum (Sum (Constant 1) (Product (Constant 3) b))
    (Product (Constant 2) (transport_expr b x c)))
    (Product (Power (Sum (Product (Constant 8) b) (Constant 1)) b) (Sum x (Constant 1)))) b.

Local Definition rebind_expr b x c :=
  Sum (Sum x (Sum (Sum (Product (Sum (Sum c b) (Constant 2))
    (Sum (Sum (Sum (Product (Constant 2) c) (Product (Constant 7) b)) x) (Constant 15))) x) b))
    (transport_expr b x c).

Lemma local_costs B X C h : B<=tower h 2 -> X<=tower h 2 -> C<=tower h 2 ->
  output_size B X C<=tower (h+39) 2 /\ rebind_size C B X<=tower (h+39) 2.
Proof.
  intros hB hX hC. pose (v:=fun i=>match i with 0=>B|1=>X|_=>C end).
  assert (hv : forall i,v i<=tower h 2) by (intros [|[|i]]; assumption).
  replace (h+39) with (h+3*12+3) by lia; split.
  - apply (cost_tower (output_expr (Input 0) (Input 1) (Input 2)) h v 12 hv); cbv; lia.
  - apply (cost_tower (rebind_expr (Input 0) (Input 1) (Input 2)) h v 12 hv); cbv; lia.
Qed.

(** Each normalized simultaneous substitution and single declaration
    transport therefore costs an additive rank plus a fixed height. *)
Theorem origin_tower J X I C h :
  X<=tower h 2 -> I<=tower h 2 -> C<=tower h 2 ->
  let Z:=pair_size X I in
  output_size (field_cap J I Z) Z C<=tower (h+J+86) 2 /\
  rebind_size C (field_cap J X X) X<=tower (h+J+65) 2.
Proof.
  intros hX hI hC Z. pose (v:=fun i=>match i with 0=>X|_=>I end).
  assert (hZ : Z<=tower (h+21) 2).
  { replace (h+21) with (h+3*6+3) by lia. apply (cost_tower (pair_expr (Input 0) (Input 1)) h v 6);
      [intros [|i]; assumption|cbv;lia|cbv;lia|lia]. }
  assert (HI : I<=tower (h+21) 2) by
    (eapply Nat.le_trans; [exact hI|apply tower_height_monotone;lia]).
  pose proof (field_cap_tower J I Z _ HI hZ) as BZ.
  pose proof (field_cap_tower J X X _ hX hX) as BX.
  split.
  - replace (h+J+86) with ((h+21+J+26)+39) by lia.
    apply (proj1 (local_costs _ _ _ _ BZ
      ltac:(eapply Nat.le_trans; [exact hZ|apply tower_height_monotone;lia])
      ltac:(eapply Nat.le_trans; [exact hC|apply tower_height_monotone;lia]))).
  - replace (h+J+65) with ((h+J+26)+39) by lia.
    apply (proj2 (local_costs _ _ _ _ BX
      ltac:(eapply Nat.le_trans; [exact hX|apply tower_height_monotone;lia])
      ltac:(eapply Nat.le_trans; [exact hC|apply tower_height_monotone;lia]))).
Qed.

End OriginalWorkerSubstitutionOrigins.
Print Assumptions OriginalWorkerSubstitutionOrigins.lifted_images.
Print Assumptions OriginalWorkerSubstitutionOrigins.cached_classification.
Print Assumptions OriginalWorkerSubstitutionOrigins.single_images.
Print Assumptions OriginalWorkerSubstitutionOrigins.substituted_origins.
Print Assumptions OriginalWorkerSubstitutionOrigins.normalized_origins.
Print Assumptions OriginalWorkerSubstitutionOrigins.normalized_declaration.
Print Assumptions OriginalWorkerSubstitutionOrigins.origin_tower.
