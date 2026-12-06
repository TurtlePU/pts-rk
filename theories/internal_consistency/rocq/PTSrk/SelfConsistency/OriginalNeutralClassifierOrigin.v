(** At a neutral application the original classifier substitutes the argument
    certificate into the function's codomain certificate. A typed auxiliary
    redex retains exactly this operation, including its declaration payloads.
    The input bounds refer only to the two original packets and their context. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Rank Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateMass CertificatePacketMass CertificatePacketRanks CertificateRankBounds
  CertificateClassifierErasure CertificateClassifierBounds CertificateClassifierGrades
  CertificateClassifierMass CertificateCacheCorrectness CertificateAdequacy
  CertificateTypingMemory CertificateBetaMemory CertificateConvertedBetaMemory
  MemoryContextCompletion MemoryContextSubstitution MemoryContextBounds MemoryContextSafety
  MemoryCoreReduction MemoryPruning MemoryMetadataNormalization NormalizedLeanBudgets
  PositiveNormalizationMemory PositiveNormalizationMemoryBounds
  PositiveNormalizationMemoryConfluence PositiveNormalizationMemoryReduction
  NormalizedNativeProfile ElementaryTowerEnvelopes.

Module OriginalNeutralClassifierOrigin.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificatePacketMass.CertificatePacketMass
  CertificateRankBounds.CertificateRankBounds CertificatePacketRanks.CertificatePacketRanks
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateClassifierGrades.CertificateClassifierGrades
  CertificateCacheCorrectness.CertificateCacheCorrectness CertificateTypingMemory.CertificateTypingMemory
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  MemoryContextCompletion.MemoryContextCompletion MemoryCoreReduction.MemoryCoreReduction
  MemoryPruning.MemoryPruning NormalizedLeanBudgets.NormalizedLeanBudgets
  CertificateConvertedBetaMemory.CertificateConvertedBetaMemory
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Lemma height_mass n (p : Certificate n) : height p<=certificate_mass p.
Proof. induction p; cbn [height certificate_mass]; lia. Qed.

Definition redex {n G A B u a b} (PA : @CertificateFor n G A (𝓤 a))
  (PB : CertificateFor (G & A) B (𝓤 b)) (U : CertificateFor G u A) :=
  application_certificate (lambda_certificate PA PB) U.

Lemma traced n G A B u a b (PA : @CertificateFor n G A (𝓤 a))
  (PB : CertificateFor (G & A) B (𝓤 b)) (U : CertificateFor G u A) D :
  pruning (retained (raw (substitution_certificate PB U)) D)
    (contract_at nil (retained (raw (redex PA PB U)) D)).
Proof.
  change (pruning (retained (raw (substitution_certificate PB U)) D)
    (Keep (memory_apply (retained (raw (lambda_certificate PA PB)) D)
      (retained (raw U) D)) (complete (embed (𝓤 b)) D))).
  apply prune_drop; cbn [retained lambda_certificate raw certificate_memory attach_type complete memory_apply].
  repeat apply prune_drop.
  eapply MemoryPruning.MemoryPruning.transitive.
  - apply MemoryContextSubstitution.MemoryContextSubstitution.completed;
      [apply CertificateBetaMemory.CertificateBetaMemory.substituted|intro i; apply MemoryPruning.MemoryPruning.reflexive].
  - unfold memory_subst; apply MemoryContextSubstitution.MemoryContextSubstitution.replaced.
    intro i; dependent elimination i as [fzero|fsucc i].
    + apply prune_drop, MemoryPruning.MemoryPruning.reflexive.
    + change (pruning (Keep (MVar i) (D i))
        (Keep (MVar i) (memory_subst (memory_shift (D i)) (retained (raw U) D)))).
      rewrite substituted_shift; apply MemoryPruning.MemoryPruning.reflexive.
Qed.

Lemma pruned_budget n (m M : memory n) K : pruning m M -> Bounded M K -> Bounded m K.
Proof.
  intros HP HB v HV.
  eapply Nat.le_trans; [apply (MemoryPruning.MemoryPruning.descendant_bound _ _ M _ (S K) HP)|
    apply HB, memory_rounds_reduces].
  - apply MemoryMetadataNormalization.MemoryMetadataNormalization.bounded_normal_rounds, HB.
  - exact HV.
Qed.

Definition packet_cap M := 12*(CertificateClassifierMass.CertificateClassifierMass.envelope M M+M+1).
Definition origin_seed M := 2*((M+1)*3^(4*packet_cap M^3))+2.
Definition origin_cap R M := tower (R+4) (origin_seed M).

Theorem origin_tower h R M : M<=tower h 2 -> origin_cap R M<=tower (h+R+43) 2.
Proof.
  intro HM; pose (x:=Input 0).
  pose (cl:=Power (Sum (Product (Constant 2) x) (Constant 4)) (Power (Constant 3) x)).
  pose (mass:=Product (Constant 12) (Sum (Sum cl x) (Constant 1))).
  pose (size:=Power (Constant 3) (Product (Constant 4) (Power mass (Constant 3)))).
  pose (e:=Sum (Product (Constant 2) (Product (Sum x (Constant 1)) size)) (Constant 2)).
  pose proof (expression_bound e h 12 (fun _=>M)
    ltac:(intro; eapply Nat.le_trans; [exact HM|apply tower_monotone; lia])
    ltac:(unfold e,size,mass,cl,x; reflexivity)) as bound.
  change (origin_seed M<=tower (h+36) 24) in bound.
  assert (Hs : origin_seed M<=tower (h+39) 2).
  { eapply Nat.le_trans; [exact bound|]. replace (h+39) with (h+36+3) by lia.
    rewrite (tower_composition (h+36) 3 2); apply tower_monotone; change (24<=2^16).
    eapply Nat.le_trans with (m:=2^5); [change (24<=32); lia|apply Nat.pow_le_mono_r; lia]. }
  unfold origin_cap; eapply Nat.le_trans; [apply tower_monotone, Hs|].
  rewrite <-tower_composition; replace (R+4+(h+39)) with (h+R+43) by lia; reflexivity.
Qed.

Lemma completed_budget n (G : Ctx nat n) (q : Certificate n) H D R M :
  @Preservation.wf nat RankSorts n G -> check G q=true -> valid_environment G H ->
  context_rank G<=R -> certificate_rank q<=S R -> (forall i,result_grade (H i)<=R) ->
  MemoryContextSafety.MemoryContextSafety.declaration_environment G D (S (S (S R))) ->
  (forall i,memory_nodes (D i)<=M) -> certificate_mass q<=packet_cap M ->
  Bounded (retained q D) (origin_cap R M).
Proof.
  intros WG HQ HE RG RQ RE RD MD MQ.
  pose proof (memory_safe _ q G H (S R) WG HQ HE ltac:(lia) RQ ltac:(intro i; specialize (RE i); lia)) as Safe.
  assert (PT : @Typing.typ nat RankSorts n G (erase (certificate_memory q)) (type q)).
  { rewrite (CertificateTypingMemory.CertificateTypingMemory.erasure _ _ _ HQ).
    exact (CertificateAdequacy.certificate_sound _ _ HQ). }
  pose proof (MemoryContextSafety.MemoryContextSafety.safe _ _ _ _ _ _ WG PT RD Safe) as CS.
  assert (ET : @Typing.typ nat RankSorts n G (erase (retained q D)) (type q)).
  { unfold retained; now rewrite MemoryContextCompletion.MemoryContextCompletion.erasure. }
  pose proof (NormalizedNativeProfile.NormalizedNativeProfile.rank_safe_memory_normal
    _ _ _ _ _ WG ET CS) as HN.
  apply (bounded_normal _ _ _ _ (memory_rounds_reduces _ _ _) HN).
  unfold origin_cap; replace (R+4) with (S (S (S (S R)))) by lia.
  eapply Nat.le_trans; [apply memory_rounds_nodes|apply tower_monotone].
  pose proof (MemoryContextBounds.MemoryContextBounds.size _ (certificate_memory q) D _ MD) as HC.
  pose proof (memory_cubic_mass _ q) as HM.
  assert (C : 3^memory_nodes (certificate_memory q)<=3^(4*packet_cap M^3)).
  { apply Nat.pow_le_mono_r; [lia|].
    eapply Nat.le_trans; [exact HM|apply Nat.mul_le_mono_l, Nat.pow_le_mono_l, MQ]. }
  unfold retained, origin_seed; nia.
Qed.

Theorem construct n (G : Ctx nat n) f u A B
  (F : CertificateFor G f (Π A B)) (U : CertificateFor G u A) H D R M :
  @Preservation.wf nat RankSorts n G -> valid_environment G H -> context_rank G<=R ->
  certificate_rank (raw F)<=R -> certificate_rank (raw U)<=R ->
  (forall i,result_grade (H i)<=R) ->
  MemoryContextSafety.MemoryContextSafety.declaration_environment G D (S (S (S R))) ->
  certificate_mass (raw F)+context_mass G<=M -> certificate_mass (raw U)<=M ->
  (forall i,certificate_mass (snd (H i))<=M) -> (forall i,memory_nodes (D i)<=M) ->
  exists a b (PA : CertificateFor G A (𝓤 a)) (PB : CertificateFor (G & A) B (𝓤 b)),
    execute (raw (application_certificate F U)) G H=(b,raw (substitution_certificate PB U)) /\
    pruning (retained (raw (substitution_certificate PB U)) D)
      (contract_at nil (retained (raw (redex PA PB U)) D)) /\
    Bounded (retained (raw (redex PA PB U)) D) (origin_cap R M) /\
    Bounded (retained (raw (substitution_certificate PB U)) D) (origin_cap R M).
Proof.
  intros WG HE HG RF RU RH GD MF MU MH MD.
  pose proof (execution_classifier _ (raw F) G H (proj1 (raw_checked F)) HE) as HQ.
  rewrite (proj2 (proj2 (raw_checked F))) in HQ.
  pose proof (CertificateClassifierMass.CertificateClassifierMass.execute_mass _ (raw F) G H M MF MH) as MQ.
  pose proof (execute_grades _ (raw F) G H R HG RF RH) as RQ.
  destruct (execute (raw F) G H) as [r q] eqn:EQ; cbn [fst snd result_grade] in HQ,MQ,RQ.
  pose (Q := {| raw:=q; raw_checked:=HQ |} : CertificateFor G (Π A B) (𝓤 r)).
  pose proof (product_parts_mass _ _ _ _ _ Q) as HM.
  pose proof (product_parts_rank _ _ _ _ _ Q) as HR.
  pose proof (extract_parts _ _ _ _ _ (proj1 (raw_checked Q)) (proj1 (proj2 (raw_checked Q)))) as XP.
  fold (product_parts Q) in XP.
  destruct (product_parts Q) as [a [b [PA PB]]] eqn:SP.
  cbn [Q raw parts_rank maximum fold_right fst snd projT1 projT2] in HM,HR,XP.
  exists a,b,PA,PB.
  split; [cbn [application_certificate raw execute]; rewrite EQ; cbn [snd]; rewrite XP; reflexivity|].
  pose proof (traced _ _ _ _ _ _ _ PA PB U D) as HT; split; [exact HT|].
  pose proof (typed_subject_mass _ _ _ _ PA) as MA.
  pose proof (typed_subject_mass _ _ _ _ PB) as MB.
  pose proof (typed_subject_mass _ _ _ _ U) as Mu.
  pose proof (packet_subject_rank _ _ _ _ PA) as RA.
  pose proof (packet_subject_rank _ _ _ _ PB) as RB.
  pose proof (packet_subject_rank _ _ _ _ U) as Ru.
  assert (Grade : certificate_rank (raw (redex PA PB U))<=S R).
  { cbn [redex application_certificate lambda_certificate raw certificate_rank maximum fold_right maxRankLiteral].
    unfold result_grade in RQ; cbn [fst snd] in RQ.
    repeat rewrite Nat.max_lub_iff in HR, RQ |- *; intuition lia. }
  assert (Mass : certificate_mass (raw (redex PA PB U))<=packet_cap M).
  { cbn [redex application_certificate lambda_certificate raw certificate_mass Bounds.nodes].
    pose proof (CertificateClassifierMass.CertificateClassifierMass.envelope_mono M (height (raw F)) M
      ltac:(pose proof (height_mass _ (raw F)); lia)).
    unfold packet_cap; lia. }
  pose proof (completed_budget _ _ _ H D R M WG
    (proj1 (raw_checked (redex PA PB U))) HE HG Grade RH GD MD Mass) as HB.
  split; [exact HB|]. eapply pruned_budget; [exact HT|].
  eapply bounded_reduct; [exact HB|apply MemoryCoreReduction.MemoryCoreReduction.reduces].
Qed.

End OriginalNeutralClassifierOrigin.
Print Assumptions OriginalNeutralClassifierOrigin.traced.
Print Assumptions OriginalNeutralClassifierOrigin.origin_tower.
Print Assumptions OriginalNeutralClassifierOrigin.completed_budget.
Print Assumptions OriginalNeutralClassifierOrigin.construct.
