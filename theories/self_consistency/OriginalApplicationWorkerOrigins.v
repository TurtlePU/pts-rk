(** Trace the hidden roots of a normalized application to the corresponding
    original application certificate, also in a typed substitution. All paths
    use original annotated beta reduction. The argument and codomain reads
    are precisely the two observations of the normalized application rule. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Reduction DefEq AbstractRewriting
  Congruence Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Morphisms.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes CertificatePackets
  CertificateAdequacy CertificateConvertedBetaMemory CertificateTypingMemory
  MemoryContextCompletion PositiveNormalizationMemory PositiveNormalizationMemorySubstitution
  PositiveNormalizationReductionProfile
  PositiveNormalizationCertificateHeight PositiveNormalizationCertificates
  PositiveNormalizationReadback PositiveNormalizationSerialization StandardReadback
  ReadbackScriptBounds ReadbackTransport NormalizationReadbackScripts
  NormalTypeSubstitutionReadback NormalFormCoherence NormalizedTypeJudgments
  NormalizedNativeProfile NormalizedSourcePackets OriginalMemoryWorkerProfile.

Module OriginalApplicationWorkerOrigins.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  PositiveNormalizationCertificateHeight.PositiveNormalizationCertificateHeight
  CertificateConvertedBetaMemory.CertificateConvertedBetaMemory
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  StandardReadback.StandardReadback ReadbackScriptBounds.ReadbackScriptBounds
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments
  OriginalMemoryWorkerProfile.OriginalMemoryWorkerProfile.

Lemma packet_typing k (G : Ctx nat k) t T (P : CertificateFor G t T) :
  @Typing.typ nat RankSorts k G t T.
Proof.
  destruct (raw_checked P) as [HP EP].
  exact (CertificateAdequacy.retarget _ _ _ _ (CertificateAdequacy.certificate_sound _ _ HP) EP).
Qed.

Lemma reduct_profile n (t u : Term nat n) K : Profile t K K ->
  reduces_to nat n t u -> Profile u K K.
Proof.
  intros HP HR; destruct (rtc_steps _ _ _ HR) as [j HJ].
  eapply profile_mono; [|apply Nat.le_refl|exact (profile_reduct _ _ _ _ _ _ HP HJ)]; lia.
Qed.

(** A finite chain budget runs the original evaluator and yields a successful
    readback script before any auxiliary typing for its result is built. *)
Lemma profile_finishes h n : forall (t : Term nat n) M,
  Profile t h M -> exists u, RkEval.normalize h t=RkEval.Finished u.
Proof.
  induction h as [|h IH]; intros t M HP; cbn [RkEval.normalize RkEval.run_steps];
    destruct (RkEval.normal_step t) as [v|] eqn:E; try (eexists; reflexivity).
  - pose proof (profile_step_positive _ _ _ _ _ HP (RkEval.normal_step_sound _ _ E)); lia.
  - exact (IH v M (profile_step _ _ _ _ _ HP (RkEval.normal_step_sound _ _ E))).
Qed.

Record bounded_read {n} (K : nat) (t v : Term nat n) (d : NCert) : Prop := {
  read_result : readN t d=Some v;
  read_steps : expansions d<=K;
  read_size : code_size (encodeN d)<=cap K K;
  read_profile : Profile v K K
}.

Lemma construct_read n (t : Term nat n) K : Profile t K K ->
  exists v d, bounded_read K t v d.
Proof.
  intro HP; destruct (profile_finishes K n t K HP) as [v Ev].
  destruct (ReadbackTransport.ReadbackTransport.finished_script K n t v Ev) as [d [Ed [Hd Md]]].
  exists v,d; constructor; [exact Ed|exact Hd| |].
  - eapply Nat.le_trans; [exact Md|].
    unfold cap; apply Nat.pow_le_mono_l; pose proof (profile_nodes _ _ _ _ HP); lia.
  - exact (reduct_profile _ _ _ _ HP (RkEval.normalize_sound _ _ _ Ev)).
Qed.

Lemma read_at_normal n (t v w : Term nat n) d :
  readN t d=Some v -> reduces_to nat n t w -> normalb w=true -> v=w.
Proof.
  intros E HR HN; eapply NormalFormCoherence.NormalFormCoherence.normal_outputs_coherent
    with (t:=t) (t':=t); [reflexivity| |split; assumption].
  split; [eapply NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback.readback_reduces;
    exact E|exact (proj1 (proj1 readback_formed _ _ _ _ E))].
Qed.

Lemma replaced_packet_profiles k n (G : Ctx nat k) t A (P : CertificateFor G t A) H
  (mu : Fin k -> memory n) K :
  profiled (memory_replace mu (retained (raw P) H)) K ->
  let s := fun i => erase (mu i) in
  Profile (replace s t) K K /\ Profile (replace s A) K K.
Proof.
  cbn zeta; intro HP; destruct (raw_checked P) as [HC [Et EA]].
  pose proof (root_profile _ _ _ HP) as HT.
  unfold retained in *.
  rewrite erase_replace, MemoryContextCompletion.MemoryContextCompletion.erasure,
    (CertificateTypingMemory.CertificateTypingMemory.erasure _ _ _ HC), Et in HT.
  split; [exact HT|].
  assert (HA : profiled (memory_replace mu (MemoryContextCompletion.MemoryContextCompletion.complete
    (embed (type (raw P))) H)) K).
  { destruct (raw P); exact (proj2 HP). }
  pose proof (root_profile _ _ _ HA) as HU.
  now rewrite erase_replace, MemoryContextCompletion.MemoryContextCompletion.erasure,
    erase_embed, EA in HU.
Qed.

(** Original typing uniqueness and normality turn the *actual* auxiliary
    classifier into a forward reduct. No completed hereditary computation
    on either classifier is used. *)
Lemma observed_type n (D : Ctx nat n) t u T U :
  @Typing.typ nat RankSorts n D t T -> reduces_to nat n t u ->
  typ D u U -> reduces_to nat n T U.
Proof.
  intros HT HR P; destruct (NormalizedNativeProfile.NormalizedNativeProfile.context_original
    _ _ _ _ P) as [HD].
  pose proof (subject_reduction' _ _ _ HT HD HR) as HT'.
  pose proof (uniqueness_of_typing D u T U HT'
    (NormalizedNativeProfile.NormalizedNativeProfile.typed_original _ _ _ _ P)) as EC.
  apply def_equiv_prop in EC as [w [HTw HUw]].
  now rewrite (NormalFormCoherence.NormalFormCoherence.normal_path_identity U w
    (type_normal _ _ _ _ P) HUw).
Qed.

Lemma normalized_context_sub n (G D : Ctx nat n)
  (HD : NormalizedSourcePackets.NormalizedSourcePackets.ContextData G D) :
  TypedSub G D (fun i => var i).
Proof.
  intro i; rewrite replace_var.
  destruct (NormalizedSourcePackets.NormalizedSourcePackets.context_lookup _ _ _ HD i)
    as [a PA d HC HR PAN].
  eapply Typing.typ_conv with (T:=D !! i) (ℓ:=a).
  - constructor.
  - exact (NormalizedNativeProfile.NormalizedNativeProfile.typed_original _ _ _ _ PA).
  - symmetry; exact (NormalizedNativeProfile.NormalizedNativeProfile.readback_equiv _ _ _ _ HR).
Qed.

Section Application.
Context {k n : nat} {G : Ctx nat k} {D : Ctx nat n}
  {f u A : Term nat k} {B : Term nat (S k)}.
Variable F : CertificateFor G f (Π A B).
Variable U : CertificateFor G u A.
Variable H : Fin k -> memory k.
Variable mu : Fin k -> memory n.
Let s := fun i => erase (mu i).
Variable K : nat.
Hypothesis HRt : profiled (memory_replace mu (retained (raw (application_certificate F U)) H)) K.
Hypothesis Hs : TypedSub G D s.

Lemma product_origins g A' B' : reduces_to nat n (replace s f) g ->
  typ D g (Π A' B') ->
  reduces_to nat n (replace s A) A' /\
  reduces_to nat (S n) (replace (transpose s) B) B'.
Proof.
  intros HF PF.
  pose proof (typing_replace G _ _ (packet_typing _ _ _ _ F) n D s Hs) as TF.
  change (@Typing.typ nat RankSorts n D (replace s f) (Π (replace s A) (replace (transpose s) B))) in TF.
  exact (rtc_Π_inversion _ _ _ _ (observed_type _ _ _ _ _ _ TF HF PF)).
Qed.

Lemma instantiated_origin B' V :
  reduces_to nat (S n) (replace (transpose s) B) B' ->
  reduces_to nat n (replace s u) V ->
  reduces_to nat n (replace s (subst B u)) (subst B' V).
Proof.
  intros RB RU; rewrite replace_subst; eapply rtc_trans with (y:=subst B' (replace s u)).
  - apply replace_rtc, RB.
  - apply rtc_sub, RU.
Qed.

(** Construct both normal product components, the argument read and the
    instantiated codomain read. Only a forward prefix for the argument is
    needed. No function typing or auxiliary application derivation is an
    input to these four bounded constructions. *)
Theorem construct_hidden_reads (v : Term nat n) : reduces_to nat n (replace s u) v ->
  exists A' B' V C da db du dc,
    bounded_read K (replace s A) A' da /\
    bounded_read K (replace (transpose s) B) B' db /\
    bounded_read K v V du /\ bounded_read K (subst B' V) C dc.
Proof.
  intro HU; destruct (replaced_packet_profiles _ _ _ _ _ (application_certificate F U) H mu K HRt)
    as [Papp PC]. fold s in Papp, PC.
  destruct (replaced_packet_profiles _ _ _ _ _ F H mu K (proj1 (proj2 (proj1 HRt))))
    as [_ Ppi]. fold s in Ppi.
  destruct (profile_app_parts _ _ _ _ _ Papp) as [_ Pu].
  destruct (profile_pi_parts _ _ _ _ _ Ppi) as [Pa Pb].
  destruct (construct_read _ _ _ Pa) as [A' [da EA]],
    (construct_read _ _ _ Pb) as [B' [db EB]],
    (construct_read _ _ _ (reduct_profile _ _ _ _ Pu HU)) as [V [du EU]].
  pose proof (NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback.readback_reduces
    _ _ _ _ (read_result _ _ _ _ EB)) as RB.
  pose proof (NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback.readback_reduces
    _ _ _ _ (read_result _ _ _ _ EU)) as RV.
  pose proof (instantiated_origin _ _ RB (rtc_trans _ _ _ _ HU RV)) as RC.
  destruct (construct_read _ _ _ (reduct_profile _ _ _ _ PC RC)) as [C [dc EC]].
  exists A',B',V,C,da,db,du,dc; auto.
Qed.

Theorem hidden_roots (g v A' : Term nat n) (B' : Term nat (S n)) V C du dc :
  reduces_to nat n (replace s f) g -> reduces_to nat n (replace s u) v ->
  typ D g (Π A' B') ->
  readN v du=Some V -> readN (subst B' V) dc=Some C ->
  reduces_to nat n (replace s A) A' /\
  reduces_to nat (S n) (replace (transpose s) B) B' /\
  reduces_to nat n (replace s (subst B u)) (subst B' V) /\
  reduces_to nat n (replace s (subst B u)) C /\
  Profile A' K K /\ Profile B' K K /\ Profile V K K /\
  Profile (subst B' V) K K /\ Profile C K K.
Proof.
  intros HF HU PF EV EC.
  destruct (product_origins _ _ _ HF PF) as [RA RB].
  pose proof (NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback.readback_reduces
    _ _ _ _ EV) as RV.
  pose proof (NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback.readback_reduces
    _ _ _ _ EC) as RC.
  assert (RUV : reduces_to nat n (replace s u) V) by (eapply rtc_trans; eassumption).
  pose proof (instantiated_origin _ _ RB RUV) as RS.
  assert (RSC : reduces_to nat n (replace s (subst B u)) C) by (eapply rtc_trans; eassumption).
  destruct (replaced_packet_profiles _ _ _ _ _ (application_certificate F U) H mu K HRt)
    as [Papp PC]. fold s in Papp, PC.
  destruct (replaced_packet_profiles _ _ _ _ _ F H mu K (proj1 (proj2 (proj1 HRt))))
    as [_ Ppi]. fold s in Ppi.
  destruct (profile_app_parts _ _ _ _ _ Papp) as [_ Pu].
  destruct (profile_pi_parts _ _ _ _ _ Ppi) as [Pa Pb].
  repeat match goal with |- _ /\ _ => split end; eauto using reduct_profile.
Qed.

(** When a replaced function exposes a lambda, the next lower-rank call
    begins before its substituted body or type has been normalized. Here
    both inputs already have paths from profiled original fields. *)
Theorem beta_reset Ann body V A' B' :
  reduces_to nat n (replace s f) (lam Ann body) -> reduces_to nat n (replace s u) V ->
  typ D (lam Ann body) (Π A' B') ->
  reduces_to nat n (replace s (app f u)) (subst body V) /\
  reduces_to nat n (replace s (subst B u)) (subst B' V) /\
  Profile (subst body V) K K /\ Profile (subst B' V) K K.
Proof.
  intros HF HU PF; destruct (product_origins _ _ _ HF PF) as [_ RB].
  pose proof (instantiated_origin _ _ RB HU) as RC.
  assert (RS : reduces_to nat n (replace s (app f u)) (subst body V)).
  { eapply rtc_trans with (y:=app (lam Ann body) V).
    - change (reduces_to nat n (app (replace s f) (replace s u)) (app (lam Ann body) V)).
      transitivity (app (lam Ann body) (replace s u)); [apply app_cong_l|apply app_cong_r]; assumption.
    - apply rtc_in, step_beta. }
  destruct (replaced_packet_profiles _ _ _ _ _ (application_certificate F U) H mu K HRt)
    as [PS PT].
  split; [exact RS|split; [exact RC|]]; split.
  - exact (reduct_profile _ _ _ _ PS RS).
  - exact (reduct_profile _ _ _ _ PT RC).
Qed.
End Application.

(** At the initial application no image-budget or typed-substitution guard
    is needed. The supplied original and normalized contexts are related by
    their actual declaration data. Scripts read exactly the fields observed
    in the normalized rule, in particular its codomain under the binder. *)
Theorem source_reads n (G D : Ctx nat n) f u A B
  (F : CertificateFor G f (Π A B)) (U : CertificateFor G u A) H K
  (contexts : NormalizedSourcePackets.NormalizedSourcePackets.ContextData G D)
  g v A' B' V C du dc :
  profiled (retained (raw (application_certificate F U)) H) K ->
  reduces_to nat n f g -> reduces_to nat n u v -> typ D g (Π A' B') ->
  readN v du=Some V -> readN (subst B' V) dc=Some C ->
  exists da db dv dC, bounded_read K A A' da /\ bounded_read K B B' db /\
    bounded_read K v V dv /\ bounded_read K (subst B' V) C dC.
Proof.
  intros HP HF HU PF EV EC.
  assert (HI : profiled (memory_replace (fun i => MVar i)
    (retained (raw (application_certificate F U)) H)) K).
  { now rewrite PositiveNormalizationMemorySubstitution.PositiveNormalizationMemorySubstitution.memory_replace_var. }
  assert (EB : replace (transpose (fun i => @var nat n i)) B=B).
  { pose proof (replace_var (Π A B)) as E; injection E; auto. }
  destruct (@construct_hidden_reads n n G f u A B F U H (fun i=>MVar i) K HI v
    ltac:(cbn [erase]; now rewrite replace_var)) as (X & Y & Z & W & da & db & dv & dC & HA & HB & HV & HC).
  cbn [erase] in HA,HB; rewrite replace_var in HA; rewrite EB in HB.
  pose proof (@product_origins n n G D f A B F (fun i=>MVar i)
    (normalized_context_sub n G D contexts) g A' B'
    ltac:(cbn [erase]; now rewrite replace_var) PF) as [RA RB].
  cbn [erase] in RA,RB; rewrite replace_var in RA; rewrite EB in RB.
  pose proof (type_normal _ _ _ _ PF) as HN; apply andb_true_iff in HN as [NA NB].
  pose proof (read_at_normal _ _ _ _ _ (read_result _ _ _ _ HA) RA NA) as EX; subst X.
  pose proof (read_at_normal _ _ _ _ _ (read_result _ _ _ _ HB) RB NB) as EY; subst Y.
  assert (Z=V) by (eapply (proj1 script_unique); [exact (read_result _ _ _ _ HV)|exact EV]);
    subst Z.
  assert (W=C) by (eapply (proj1 script_unique); [exact (read_result _ _ _ _ HC)|exact EC]);
    subst W.
  exists da,db,dv,dC; auto.
Qed.

End OriginalApplicationWorkerOrigins.
Print Assumptions OriginalApplicationWorkerOrigins.normalized_context_sub.
Print Assumptions OriginalApplicationWorkerOrigins.construct_hidden_reads.
Print Assumptions OriginalApplicationWorkerOrigins.hidden_roots.
Print Assumptions OriginalApplicationWorkerOrigins.beta_reset.
Print Assumptions OriginalApplicationWorkerOrigins.source_reads.
