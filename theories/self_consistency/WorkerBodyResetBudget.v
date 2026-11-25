(** Uniform cost along typed worker paths. Ordinary premise descent,
    including a computed binder declaration, preserves a single bound on
    scope plus every reduct size. Only a strict worker-rank drop increases
    its height. The lower call starts with its actual substituted memory. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Rank Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds
  MemoryFieldCoverage MemoryScopeCoverage MemoryLiteralBounds MemoryCoreReduction PositiveNormalizationReadback
  NormalizedTypeJudgments NormalizedTypingMemory NormalizedLeanBudgets NormalizedLeanMemory NormalizedLeanOperations
  NormalizedGradeSupport NormalizedScopeFields NormalizedAssemblyBounds NormalizedReadbackScopes
  NormalizedLiteralSupport WorkerBodyMemoryBounds.

Module WorkerBodyResetBudget.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryFieldCoverage.MemoryFieldCoverage MemoryScopeCoverage.MemoryScopeCoverage MemoryLiteralBounds.MemoryLiteralBounds
  PositiveNormalizationReadback.PositiveNormalizationReadback NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedLeanBudgets.NormalizedLeanBudgets
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanOperations.NormalizedLeanOperations
  NormalizedGradeSupport.NormalizedGradeSupport NormalizedScopeFields.NormalizedScopeFields
  NormalizedAssemblyBounds.NormalizedAssemblyBounds WorkerBodyMemoryBounds.WorkerBodyMemoryBounds.

Inductive state : Type :=
| point {n} (D:Ctx nat n) (W:wf D) (m:memory n) : state.
Definition resources R h (s:state) := match s with @point n D W m=>
  (forall v,memory_reduces n m v -> n+memory_nodes v<=cap R h) /\
  context_scopes W<=cap R h /\ context_fields W<=cap R h /\ wf_supported R W /\ S (literals m)<=R end.

Inductive side {n} : memory n ->memory n->Prop :=
| pi_dom a b : side (MPi a b) a
| lam_dom a b : side (MLam a b) a
| app_fun f u : side (MApp f u) f
| app_arg f u : side (MApp f u) u
| keep_value t g : side (Keep t g) t
| keep_evidence t g : side (Keep t g) g.

Inductive binder {n} (a:memory n) (b:memory (S n)) : memory n->Prop :=
| product_binder : binder a b (MPi a b)
| lambda_binder : binder a b (MLam a b).

Lemma side_resources R h n (D:Ctx nat n) (W:wf D) m m' :
  side m m' -> resources R h (point D W m) -> resources R h (point D W m').
Proof.
  intros H [M [S [F [G L]]]];split;[|destruct H;cbn [literals] in L;repeat split;assumption||lia].
  intros v V;destruct H.
  all: first [specialize (M _ (reduces_pi _ _ _ _ _ V (rtc_refl _ _)))|
    specialize (M _ (reduces_lam _ _ _ _ _ V (rtc_refl _ _)))|
    specialize (M _ (reduces_app _ _ _ _ _ V (rtc_refl _ _)))|
    specialize (M _ (reduces_app _ _ _ _ _ (rtc_refl _ _) V))|
    specialize (M _ (reduces_keep _ _ _ _ _ V (rtc_refl _ _)))|
    specialize (M _ (reduces_keep _ _ _ _ _ (rtc_refl _ _) V))];cbn [memory_nodes] in M;lia.
Qed.

Lemma binder_resources R h n (D:Ctx nat n) (W:wf D) (a:memory n) b m k A ell
  (PA:typ D A (𝓤 ell)) (NA:normalb A=true) :
  binder a b m -> covers (canonical PA) (memory_rounds k a) ->
  resources R h (point D W m) -> resources R h (point (D&A) (wf_extend D A ell PA NA) b).
Proof.
  intros BD C [M [S [F [G L]]]].
  assert (Hside:side m a) by (destruct BD; constructor).
  destruct (side_resources R h _ D W _ _ Hside ltac:(repeat split;assumption)) as [MA [_ [_ [_ LA]]]].
  pose proof (MA _ (memory_rounds_reduces n k a)) as bound.
  pose proof (source_literals _ _ _ _ PA _ _ C) as LP.
  pose proof (NormalizedLiteralSupport.NormalizedLiteralSupport.type_literals _ _ _ _ PA) as HT.
  pose proof (NormalizedLiteralSupport.NormalizedLiteralSupport.subject_literals _ _ _ _ PA) as HS.
  cbn [RankEstimate.maxRankLiteral] in HT.
  assert (support:typ_supported R PA).
  { apply (proj2 normal_support _ _ _ _ PA R).
    - exact (proj1 supported_literals _ _ W R G).
    - exact (proj1 NormalizedLiteralSupport.NormalizedLiteralSupport.supported_context_grades _ _ W R G).
    - lia.
    - cbn [RankEstimate.maxRankLiteral];lia.
    - exact NA.
    - apply sort_classified;exact W. }
  pose proof (NormalizedReadbackScopes.NormalizedReadbackScopes.covered_output _ _ _ _ PA W _ _ NA S C
    (Nat.le_trans _ _ _ (scope_nodes _ _) bound)) as scope.
  pose proof (field_bound _ _ _ C) as covered_fields.
  pose proof (fields_nodes _ (memory_rounds k a)) as bounded_fields.
  assert (typing_fields PA<=cap R h) as fields by (apply (canonical_complete _ _ _ _ PA W); assumption||lia).
  assert (bodybound:forall v,memory_reduces (Datatypes.S n) b v -> Datatypes.S n+memory_nodes v<=cap R h).
  { intros v Hv;destruct BD;
      [specialize (M _ (reduces_pi _ _ _ _ _ (rtc_refl _ _) Hv))|
       specialize (M _ (reduces_lam _ _ _ _ _ (rtc_refl _ _) Hv))];cbn [memory_nodes] in M;lia. }
  split;[exact bodybound|].
  pose proof (bodybound _ (rtc_refl _ _)) as child.
  cbn [context_scopes context_fields wf_supported];repeat split;try lia;try assumption.
  destruct BD;cbn [literals] in L;lia.
Qed.

Definition cost R:=2*R+313.

Section Beta.
Context {n} (D:Ctx nat n) (W:wf D) Ann body A B da a b
  (PAnn:typ D Ann (𝓤 a)) (read_ann:readN Ann da=Some A)
  (PA:typ D A (𝓤 a)) (PB:typ (D&A) B (𝓤 b)) (NB:normalb B=true)
  (Pbody:typ (D&A) body B) u (PU:typ D u A).
Let PF:=typ_lambda D Ann body A B da a b PAnn read_ann PA PB NB Pbody.
Lemma reset_resources R h f x kf ku :
  covers (canonical PF) (memory_rounds kf f) -> covers (canonical PU) (memory_rounds ku x) ->
  normalb (lam Ann body)=true -> normalb u=true -> resources R h (point D W (MApp f x)) ->
  resources R (h+cost R) (point D W (memory_subst (lean Pbody) (canonical PU))).
Proof.
  intros HF HX NF NU [M [S [F [G L]]]].
  pose proof (M _ (rtc_refl _ _)) as here.
  assert (shared:MemoryCoreReduction.MemoryCoreReduction.shared (MApp f x) (cap R h)).
  { apply MemoryCoreReduction.MemoryCoreReduction.initial;intros v HV;specialize (M _ HV);lia. }
  destruct (source_grades D W Ann body A B da a b PAnn read_ann PA PB NB Pbody u PU f x kf ku R
    HF HX NF NU G L) as [RF [RU LP]].
  destruct (matched_body D W Ann body A B da a b PAnn read_ann PA PB NB Pbody u PU f x kf ku R h
    shared HF HX NF NU RF RU ltac:(lia) S F) as [_ [_ [_ lower]]].
  assert (lhs:cap R h<=cap R (h+2*R+297)) by (apply cap_mono;lia).
  assert (upper:cap R h<=cap R (h+cost R)) by (apply cap_mono;lia).
  split;[|repeat split;assumption||lia].
  intros v V;specialize (lower _ V);unfold cost;replace (h+(2*R+313)) with ((h+2*R+297)+16) by lia.
  pose proof (cap_linear R (h+2*R+297));lia.
Qed.
End Beta.

Inductive edge : nat->state->nat->state->Prop :=
| field r n (D:Ctx nat n) W m m' : side m m' -> edge r (point D W m) r (point D W m')
| reduced r n (D:Ctx nat n) W m m' : memory_reduces n m m' -> edge r (point D W m) r (point D W m')
| bound_body r n (D:Ctx nat n) W a b m A ell (PA:typ D A (𝓤 ell)) NA :
    binder a b m -> covers (canonical PA) (memory_rounds (S r) a) ->
    edge r (point D W m) r (point (D&A) (wf_extend D A ell PA NA) b)
| generated q n (D:Ctx nat n) W f x Ann body A B da a b
    (PAnn:typ D Ann (𝓤 a)) er (PA:typ D A (𝓤 a)) (PB:typ (D&A) B (𝓤 b)) NB (Pbody:typ (D&A) body B)
    u (PU:typ D u A) :
    covers (canonical (typ_lambda D Ann body A B da a b PAnn er PA PB NB Pbody)) (memory_rounds (S(S q)) f) ->
    covers (canonical PU) (memory_rounds (S(S q)) x) -> normalb (lam Ann body)=true -> normalb u=true ->
    edge (S q) (point D W (MApp f x)) q (point D W (memory_subst (lean Pbody) (canonical PU))).

Inductive path r (s:state) : nat->state->Prop :=
| start : path r s r s
| follow p u q v : path r s p u -> edge p u q v -> path r s q v.

Lemma edge_rank r s q v : edge r s q v -> q<=r.
Proof. intros E;destruct E;lia. Qed.
Lemma path_rank r s q v : path r s q v -> q<=r.
Proof. intros E;induction E;[lia|pose proof (edge_rank _ _ _ _ H);lia]. Qed.

Theorem uniform R h r s q v : path r s q v -> resources R h s ->
  resources R (h+(r-q)*cost R) v.
Proof.
  intros H initial;induction H as [|p u q v prior IH e].
  - replace (h+(r-r)*cost R) with h by (rewrite Nat.sub_diag;lia);exact initial.
  - pose proof (path_rank _ _ _ _ prior) as hp;destruct e.
    + eapply side_resources;eassumption.
    + destruct IH as [M [S [F [G L]]]];split.
      * intros z Z;apply M;eapply rtc_trans;eassumption.
      * rewrite (reduction_literals _ _ _ H);repeat split;assumption.
    + eapply binder_resources;eassumption.
    + replace (h+(r-q)*cost R) with ((h+(r-Datatypes.S q)*cost R)+cost R) by
        (replace (r-q) with (S (r-S q)) by lia;rewrite Nat.mul_succ_l;lia).
      eapply reset_resources;eassumption.
Qed.
End WorkerBodyResetBudget.
Print Assumptions WorkerBodyResetBudget.binder_resources.
Print Assumptions WorkerBodyResetBudget.reset_resources.
Print Assumptions WorkerBodyResetBudget.uniform.
