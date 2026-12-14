(** Reconstruct the whole input of a lower-rank replacement from the
    generated lambda and argument in one shared application. The size of
    an arbitrary covered memory may include duplicated metadata. Whole
    normalized typing memories are instead reconstructed from their fields,
    scopes and supported grades. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Rank Greedy Bounds Runtime RedexRanks Safety Morphisms.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds PositiveNormalizationMemoryConfluence
  MemoryPruning MemoryFieldCoverage MemoryCoreReduction MemoryScopeCoverage
  NormalizedTypeJudgments NormalizedTypingMemory NormalizedGradeSupport NormalizedScopeFields
  NormalizedNativeProfile NormalizedLeanBudgets NormalizedLeanMemory NormalizedLeanOperations
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedLiteralSupport MemoryLiteralBounds
  NormalizedLeanTransport NormalizedReadbackScopes NormalizedAssemblyBounds OriginalNeutralClassifierOrigin
  WorkerBodySharedMemory.

Module WorkerBodyMemoryBounds.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryPruning.MemoryPruning MemoryFieldCoverage.MemoryFieldCoverage MemoryScopeCoverage.MemoryScopeCoverage
  MemoryCoreReduction.MemoryCoreReduction NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedScopeFields.NormalizedScopeFields NormalizedLeanBudgets.NormalizedLeanBudgets
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanOperations.NormalizedLeanOperations
  NormalizedNativeProfile.NormalizedNativeProfile NormalizedAssemblyBounds.NormalizedAssemblyBounds
  WorkerBodySharedMemory.WorkerBodySharedMemory MemoryLiteralBounds.MemoryLiteralBounds.

Lemma shared_typing n (G:Ctx nat n) t T (P:typ G t T) (W:wf G) R h :
  normalb t=true -> typ_supported R P -> shared (canonical P) (cap R h) ->
  n<=cap R h -> context_scopes W<=cap R h -> context_fields W<=cap R h ->
  memory_nodes (typing_memory P)<=cap R (h+R+280).
Proof.
  intros HN HP H HW HD HF.
  pose proof (scopes_bounded _ _ _ H) as HK.
  pose proof (fields_bounded _ _ _ H) as HM.
  pose proof (cap_linear R h) as E; pose proof (cap_seed R h).
  replace (h+R+280) with (h+16+R+264) by lia.
  apply (reassemble _ _ _ _ P R (h+16) HP).
  - apply (NormalizedReadbackScopes.NormalizedReadbackScopes.covered_output _ _ _ _ P W (canonical P));
      [exact HN|lia|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive|lia].
  - apply (canonical_complete _ _ _ _ P W); [exact HN|lia|lia].
Qed.

(** Use original typed substitution and original rank safety of the full
    two finite typing memories. The normalized hereditary worker is not an
    input to this bound. *)
Lemma substituted_bounds n (G:Ctx nat n) A u b B a
  (PA:typ G A (𝓤 a)) (PU:typ G u A) (PB:typ (G&A) b B) R h :
  a<=R -> typ_supported R PU -> typ_supported R PB ->
  memory_nodes (typing_memory PU)<=cap R h -> memory_nodes (typing_memory PB)<=cap R h ->
  Bounded (memory_subst (lean PB) (canonical PU)) (cap R (h+R+17)).
Proof.
  intros HA HU HB MU MB.
  set (U:=typing_memory PU); set (body:=typing_memory PB).
  assert (EU:erase U=u) by apply (proj2 memory_erasure).
  assert (EB:erase body=b) by apply (proj2 memory_erasure).
  destruct (context_original _ _ _ _ PU) as [WG].
  destruct (context_original _ _ _ _ PB) as [WGA].
  pose proof (typed_original _ _ _ _ PU) as PTu.
  pose proof (typed_original _ _ _ _ PB) as PTb.
  pose proof (typed_original _ _ _ _ PA) as PTa.
  assert (tr:TypeRank G (erase U) a) by (rewrite EU; exists A; split; assumption).
  pose proof (memory_safe_substitution _ G U A body B R a WG WGA
    ltac:(now rewrite EU) ltac:(now rewrite EB) tr
    (proj2 memory_supported _ _ _ _ PU R HU) (proj2 memory_supported _ _ _ _ PB R HB)) as SAFE.
  replace (Nat.max R a) with R in SAFE by lia.
  assert (HT:@Typing.typ nat RankSorts n G (erase (memory_subst body U)) (subst B u)).
  { rewrite erase_subst,EU,EB.
    eapply typing_replace; [exact PTb|apply typed_sub_single;exact PTu]. }
  pose proof (rank_safe_memory_normal _ R _ G _ WG HT SAFE) as HN.
  assert (full:Bounded (memory_subst body U) (cap R (h+R+17))).
  { apply (bounded_normal _ _ _ _ (memory_rounds_reduces _ _ _) HN).
    eapply Nat.le_trans; [apply memory_rounds_nodes|].
    eapply Nat.le_trans; [apply tower_monotone|apply cap_profile].
    pose proof (memory_subst_nodes _ body U).
    assert (memory_nodes body*memory_nodes U<=cap R h*cap R h)
      by (apply Nat.mul_le_mono; assumption).
    lia. }
  assert (raw:Bounded (memory_subst (lean PB) (lean PU)) (cap R (h+R+17))).
  { eapply OriginalNeutralClassifierOrigin.OriginalNeutralClassifierOrigin.pruned_budget; [|exact full].
    apply MemoryPruning.MemoryPruning.substituted; apply lean_pruned. }
  eapply bounded_reduct; [exact raw|].
  unfold memory_subst; apply NormalizedLeanTransport.NormalizedLeanTransport.images_reduced.
  intro i; dependent elimination i as [fzero|fsucc i]; cbn [fin_match]; [apply pass_reduces|constructor].
Qed.

Lemma source_literals n (G:Ctx nat n) t T (P:typ G t T) (m:memory n) k :
  covers (canonical P) (memory_rounds k m) -> literals (lean P)<=literals m.
Proof.
  intro C; pose proof (covered_literals _ _ _ C) as H.
  unfold canonical in H; rewrite (reduction_literals _ _ _ (pass_reduces n (lean P))),
    (reduction_literals _ _ _ (memory_rounds_reduces n k m)) in H; exact H.
Qed.

Section Matched.
Context {n} (G:Ctx nat n) (W:wf G) (Ann:Term nat n) body A B da a b
  (PAnn:typ G Ann (𝓤 a)) (read_ann:PositiveNormalizationReadback.PositiveNormalizationReadback.readN Ann da=Some A)
  (PA:typ G A (𝓤 a)) (PB:typ (G&A) B (𝓤 b)) (normal_B:normalb B=true)
  (Pbody:typ (G&A) body B) (u:Term nat n) (PU:typ G u A).
Let PF:=typ_lambda G Ann body A B da a b PAnn read_ann PA PB normal_B Pbody.

(** These local coverage witnesses are the results of the two sibling
    computations. Both can be consumed before the body computation starts. *)
Theorem matched_body (f0 u0:memory n) kf ku R h :
  shared (MApp f0 u0) (cap R h) ->
  covers (canonical PF) (memory_rounds kf f0) -> covers (canonical PU) (memory_rounds ku u0) ->
  normalb (lam Ann body)=true -> normalb u=true -> typ_supported R PF -> typ_supported R PU ->
  n<=cap R h -> context_scopes W<=cap R h -> context_fields W<=cap R h ->
  shared (memory_subst (canonical Pbody) (canonical PU)) (cap R h) /\
  memory_nodes (typing_memory Pbody)<=cap R (h+R+280) /\
  memory_nodes (typing_memory PU)<=cap R (h+R+280) /\
  Bounded (memory_subst (lean Pbody) (canonical PU)) (cap R (h+2*R+297)).
Proof.
  intros H HF HU NF NU RF RU HC HK HS.
  pose proof (operand_results _ _ _ _ _ _ _ _ H HF HU) as HP.
  destruct (application_rep _ _ _ _ HP) as (f & v & Hfv & CF & CU).
  destruct (bounded_app _ _ _ _ Hfv) as [Bf Bv].
  assert (SF:shared (canonical PF) (cap R h)) by (exists f; auto).
  assert (SU:shared (canonical PU) (cap R h)) by (exists v; auto).
  pose proof (shared_typing _ _ _ _ PF W R h NF RF SF HC HK HS) as MF.
  pose proof (shared_typing _ _ _ _ PU W R h NU RU SU HC HK HS) as MU.
  assert (MB:memory_nodes (typing_memory Pbody)<=cap R (h+R+280)).
  { cbn [PF typing_memory memory_nodes] in MF; lia. }
  split.
  - exact (proj2 (proj2 (matched _ f0 u0 (canonical PAnn) (canonical Pbody)
      (MPi (canonical PA) (canonical PB)) (canonical PU) kf ku _ H HF HU))).
  - split; [exact MB|split; [exact MU|]].
    replace (h+2*R+297) with ((h+R+280)+R+17) by lia.
    cbn [PF typ_supported] in RF.
    apply (substituted_bounds _ G A u body B a PA PU Pbody R (h+R+280)); intuition lia.
Qed.
(** Every retained sort literal of the lower input is already present in the
    original two operands. One reserved successor suffices at every reset. *)
Theorem source_grades (f0 u0:memory n) kf ku R :
  covers (canonical PF) (memory_rounds kf f0) -> covers (canonical PU) (memory_rounds ku u0) ->
  normalb (lam Ann body)=true -> normalb u=true -> wf_supported R W ->
  S (literals (MApp f0 u0))<=R ->
  typ_supported R PF /\ typ_supported R PU /\
    literals (memory_subst (lean Pbody) (canonical PU))<=literals (MApp f0 u0).
Proof.
  intros HF HU NF NU RW LR.
  pose proof (source_literals _ _ _ _ PF _ _ HF) as LF.
  pose proof (source_literals _ _ _ _ PU _ _ HU) as LU.
  pose proof (NormalizedLiteralSupport.NormalizedLiteralSupport.subject_literals _ _ _ _ PF) as SF.
  pose proof (NormalizedLiteralSupport.NormalizedLiteralSupport.type_literals _ _ _ _ PF) as TF.
  pose proof (NormalizedLiteralSupport.NormalizedLiteralSupport.subject_literals _ _ _ _ PU) as SU.
  pose proof (NormalizedLiteralSupport.NormalizedLiteralSupport.type_literals _ _ _ _ PU) as TU.
  pose proof (NormalizedLiteralSupport.NormalizedLiteralSupport.type_literals _ _ _ _ PA) as LA.
  pose proof (NormalizedLiteralSupport.NormalizedLiteralSupport.type_literals _ _ _ _ PB) as LB.
  cbn [RankEstimate.maxRankLiteral] in LA,LB.
  cbn [PF lean literals] in LF; cbn [literals] in LR |- *.
  pose proof (proj1 supported_literals _ _ W R RW) as CL.
  pose proof (proj1 NormalizedLiteralSupport.NormalizedLiteralSupport.supported_context_grades _ _ W R RW) as CG.
  pose proof (type_normal _ _ _ _ PU) as NA.
  pose (prod:=typ_product G A B A (NormalizationReadbackScripts.NormalizationReadbackScripts.quote A)
    a b PA (proj2 (NormalizationReadbackScripts.NormalizationReadbackScripts.quote_normal _ _ NA)) PB).
  split.
  - apply (proj2 normal_support _ _ _ _ PF R); try assumption.
    + cbn [PF lean literals] in SF; lia.
    + cbn [PF lean literals] in TF; lia.
    + exists (Nat.max (S a) b); split; [lia|constructor; exact prod].
  - split.
    + apply (proj2 normal_support _ _ _ _ PU R); try assumption; try lia.
      exists a; split; [lia|constructor; exact PA].
    + eapply Nat.le_trans; [apply substitution_upper|].
      unfold canonical; rewrite (reduction_literals _ _ _ (pass_reduces n (lean PU))); lia.
Qed.
End Matched.
End WorkerBodyMemoryBounds.
Print Assumptions WorkerBodyMemoryBounds.shared_typing.
Print Assumptions WorkerBodyMemoryBounds.substituted_bounds.
Print Assumptions WorkerBodyMemoryBounds.matched_body.
Print Assumptions WorkerBodyMemoryBounds.source_grades.
