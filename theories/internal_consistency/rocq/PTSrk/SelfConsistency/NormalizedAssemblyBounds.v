(** Fixed-height assembly operations for actual auxiliary witnesses.
    Bounds are charged to input memory; no output proof depth is iterated. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationReadback NormalizedTypeJudgments NormalizedTypeStructure
  NormalizedTypingMemory NormalizedTypingMemoryUnique NormalizedGradeSupport
  NormalizedRedexAllowance NormalizedLeanMemory NormalizedLeanReadback MemoryPruning
  NormalizedScopeFields NormalizedScopeStructure NormalizedReadbackScopes
  NormalizedClassifierFields NormalizedHornCompleteResources ElementaryTowerEnvelopes.
Module NormalizedAssemblyBounds.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedRedexAllowance.NormalizedRedexAllowance NormalizedLeanMemory.NormalizedLeanMemory
  NormalizedScopeFields.NormalizedScopeFields NormalizedScopeStructure.NormalizedScopeStructure
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Definition cap R h:=tower h (R+128).
Lemma cap_mono R h k:h<=k -> cap R h<=cap R k.
Proof. apply tower_height_monotone. Qed.
Lemma cap_seed R h:R+128<=cap R h.
Proof. change (cap R 0<=cap R h);apply cap_mono;lia. Qed.
Lemma exp_strict n:S n<=2^n.
Proof. induction n;[reflexivity|rewrite Nat.pow_succ_r';nia]. Qed.
Lemma height_add seed c:seed+c<=tower c seed.
Proof. induction c;[cbn [tower];lia|cbn [tower];pose proof (exp_strict (tower c seed));lia]. Qed.
Lemma absorb_seed h seed c:tower h (seed+c)<=tower (h+c) seed.
Proof. rewrite tower_composition;apply tower_monotone,height_add. Qed.
Lemma cap_expression e R h v:(forall i,v i<=cap R h) -> constants e<=R+128 ->
  value e v<=cap R (h+4*depth e).
Proof.
  intros HV HC;pose proof (expression_bound e h (R+128) v HV HC) as H.
  eapply Nat.le_trans;[exact H|];unfold cap.
  replace (h+4*depth e) with ((h+3*depth e)+depth e) by lia;apply absorb_seed.
Qed.
Lemma cap_linear R h:20*(cap R h+1)<=cap R (h+16).
Proof.
  pose (e:=Product (Constant 20) (Sum (Input 0) (Constant 1))).
  pose proof (cap_expression e R h (fun _=>cap R h) (fun _=>Nat.le_refl _)
    ltac:(unfold e;cbn [constants];lia)) as H.
  change (20*(cap R h+1)<=cap R (h+8)) in H.
  eapply Nat.le_trans;[exact H|apply cap_mono;lia].
Qed.
Lemma cap_square R h:2*(cap R h*cap R h)+2<=cap R (h+16).
Proof.
  pose (e:=Sum (Product (Constant 2) (Product (Input 0) (Input 0))) (Constant 2)).
  pose proof (cap_expression e R h (fun _=>cap R h) (fun _=>Nat.le_refl _)
    ltac:(unfold e;cbn [constants];lia)) as H.
  change (2*(cap R h*cap R h)+2<=cap R (h+12)) in H.
  eapply Nat.le_trans;[exact H|apply cap_mono;lia].
Qed.
Lemma cap_profile R h:tower (S R) (2*(cap R h*cap R h)+2)<=cap R (h+R+17).
Proof.
  eapply Nat.le_trans;[apply tower_monotone,cap_square|].
  unfold cap;rewrite <-tower_composition;replace (S R+(h+16)) with (h+R+17) by lia;reflexivity.
Qed.
Lemma cap_readback R h:tower (S R) (2*cap R h+2)<=cap R (h+R+17).
Proof.
  eapply Nat.le_trans with (m:=tower (S R) (2*(cap R h*cap R h)+2));
    [apply tower_monotone;pose proof (cap_seed R h);nia|apply cap_profile].
Qed.

Theorem extracted_context_memory :
  (forall n (G:Ctx nat n),wf G->True) /\
  (forall n (G:Ctx nat n) t T (P:typ G t T),
    memory_nodes (context_memory (context_of_typ P))<=memory_nodes (typing_memory P)).
Proof. apply judgment_induction;intros;cbn [context_of_typ typing_memory memory_nodes];try exact I;lia. Qed.
Lemma context_memory_bound n (G:Ctx nat n) t T (P:typ G t T) (W:wf G):
  memory_nodes (context_memory W)<=memory_nodes (typing_memory P).
Proof.
  rewrite (proj1 (proj1 NormalizedTypingMemoryUnique.NormalizedTypingMemoryUnique.unique
    _ _ W (context_of_typ P)));apply (proj2 extracted_context_memory).
Qed.
Lemma lean_memory_bound n (G:Ctx nat n) t T (P:typ G t T):
  memory_nodes (lean P)<=memory_nodes (typing_memory P).
Proof. apply MemoryPruning.MemoryPruning.nodes,lean_pruned. Qed.
Lemma context_scope_memory n (G:Ctx nat n) (W:wf G):
  context_scopes W<=n+memory_nodes (context_memory W).
Proof. pose proof (proj1 scope_size _ _ W);pose proof (proj1 size_memory _ _ W);lia. Qed.

Theorem reassemble n (G:Ctx nat n) t T (P:typ G t T) R h:
  typ_supported R P -> typing_scopes P<=cap R h -> typing_fields P<=cap R h ->
  memory_nodes (typing_memory P)<=cap R (h+R+264).
Proof.
  intros HR HK HF;pose proof (cap_seed R h) as HS.
  pose proof (NormalizedHornCompleteResources.NormalizedHornCompleteResources.actual_memory_tower
    _ _ _ _ P R (cap R h) (cap R h) h (R+128) HR HK HF ltac:(lia) ltac:(change (R<=cap R h);lia)
    (Nat.le_refl _) (Nat.le_refl _)) as H.
  eapply Nat.le_trans;[exact H|];unfold cap.
  replace (h+R+264) with ((h+R+200)+64) by lia;apply absorb_seed.
Qed.

Theorem classifier_memory n (G:Ctx nat n) t T (P:typ G t T) r (Q:typ G T (𝓤 r)) R h:
  typ_supported R Q -> n<=cap R h -> memory_nodes (typing_memory P)<=cap R h ->
  memory_nodes (typing_memory Q)<=cap R (h+R+280).
Proof.
  intros HR Hn HP.
  pose proof (NormalizedClassifierFields.NormalizedClassifierFields.classifier_fields _ _ _ _ P _ Q) as HF.
  pose proof (proj2 fields_retained _ _ _ _ P) as HFP.
  pose proof (classifier_scopes _ _ _ _ P _ Q) as HK.
  pose proof (cap_linear R h) as HC.
  replace (h+R+280) with ((h+16)+R+264) by lia.
  apply (reassemble _ _ _ _ Q R (h+16) HR);lia.
Qed.

Theorem readback_memory n (G:Ctx nat n) t T (P:typ G t T) d v V (Q:typ G v V) R h:
  typ_supported R P -> typ_supported R Q -> readN t d=Some v ->
  n<=cap R h -> memory_nodes (typing_memory P)<=cap R h ->
  memory_nodes (typing_memory Q)<=cap R (h+2*R+297).
Proof.
  intros HP HQ ER Hn HM;pose (W:=context_of_typ P).
  pose proof (context_memory_bound _ _ _ _ P W) as HW.
  pose proof (proj1 fields_retained _ _ W) as HWF.
  pose proof (context_scope_memory _ _ W) as HWK.
  pose proof (lean_memory_bound _ _ _ _ P) as HL.
  pose proof (supported_allowance _ _ _ _ P R HP) as HA.
  pose proof (cap_readback R h) as HR.
  pose proof (NormalizedLeanReadback.NormalizedLeanReadback.bounded_fields
    _ _ _ _ P R (cap R h) d v V Q W (cap R h) HA ltac:(lia) ltac:(lia) ER) as HF.
  pose proof (NormalizedReadbackScopes.NormalizedReadbackScopes.bounded_readback
    _ _ _ _ P R (cap R h) d v V Q W (n+cap R h) HA ltac:(lia) ltac:(lia) ER) as HK.
  pose proof (cap_mono R h (h+R+17) ltac:(lia)) as HC.
  pose proof (cap_linear R (h+R+17)) as HSum.
  replace (h+2*R+297) with ((h+R+17+16)+R+264) by lia.
  apply (reassemble _ _ _ _ Q R (h+R+17+16) HQ);lia.
Qed.
End NormalizedAssemblyBounds.
Print Assumptions NormalizedAssemblyBounds.reassemble.
Print Assumptions NormalizedAssemblyBounds.classifier_memory.
Print Assumptions NormalizedAssemblyBounds.readback_memory.
