(** The subject allowance bounds the COMPLETE existing typing memory.
    Classifier and normal-argument fields contribute zero allowance. Thus
    arbitrary reduction does not require a new grade-support estimate. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeClassifier NormalizedTypeReduction
  NormalizedRedexAllowance PositiveNormalizationMemory PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence PositiveNormalizationMemoryBounds
  NormalizedMemorySafety NormalizedMemoryDescent NormalizedTypingMemory NormalizedMemoryFields.
Module NormalizedAllowanceFields.
Import PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeClassifier.NormalizedTypeClassifier NormalizedTypeReduction.NormalizedTypeReduction
  NormalizedRedexAllowance.NormalizedRedexAllowance PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  NormalizedMemorySafety.NormalizedMemorySafety NormalizedMemoryDescent.NormalizedMemoryDescent
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedMemoryFields.NormalizedMemoryFields.

Theorem allowance_memory :
  (forall n (G : Ctx nat n) (W : wf G) R,Safe (context_memory W) G R) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T) R,
    allowance P<=R -> Safe (typing_memory P) G R).
Proof.
  apply judgment_induction.
  - intro R;apply sort_safe;exact wf_empty.
  - intros n G A a PA IH HA R;cbn [context_memory];apply safe_keep.
    + apply sort_safe;exact (wf_extend G A a PA HA).
    + apply (safe_weakened _ _ _ _ _ _ PA HA),IH;rewrite (normal_zero _ _ _ _ PA HA);lia.
  - intros n G i W IH R HP;cbn [typing_memory];apply safe_keep.
    + apply safe_keep;[apply sort_safe;exact W|apply IH].
    + apply sort_safe;exact W.
  - intros n G i W IH R HP;cbn [typing_memory];apply safe_keep.
    + apply safe_keep;[apply variable_safe;exact W|apply IH].
    + destruct (lookup_classifier n G W i) as [a PA].
      apply (normal_embed _ _ _ _ PA);exact (proj1 judgment_normality _ _ W i).
  - intros n G Ann B A da a b PAnn IHAnn HR PB IHB R HP.
    cbn [allowance] in HP.
    pose proof (IHAnn R (ltac:(lia))) as SA;pose proof (IHB R (ltac:(lia))) as SB.
    destruct (readback_preserves _ _ _ _ _ _ PAnn HR) as [PAN].
    cbn [typing_memory];apply safe_keep.
    + eapply product_safe with (N:=A) (da:=da) (a:=a) (b:=b).
      * rewrite (proj2 memory_erasure);exact PAnn.
      * rewrite (proj2 memory_erasure);exact PB.
      * rewrite (proj2 memory_erasure);exact HR.
      * exact SA.
      * exact SB.
    + apply safe_keep;[apply sort_safe;exact (context_of_typ PAnn)|].
      apply (normal_embed _ _ _ _ PAN);exact (proj1 (proj1 readback_formed _ _ _ _ HR)).
  - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt R HP.
    pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
    assert (HA : allowance PA<=R) by (rewrite (normal_zero _ _ _ _ PA HNA);lia).
    assert (HB : allowance PB<=R) by (rewrite (normal_zero _ _ _ _ PB HNB);lia).
    cbn [allowance] in HP.
    pose proof (IHAnn R (ltac:(lia))) as SAnn;pose proof (IHt R (ltac:(lia))) as St.
    pose proof (IHA R HA) as SA;pose proof (IHB R HB) as SB.
    cbn [typing_memory];apply safe_keep.
    + split.
      * cbn [erase];rewrite !(proj2 memory_erasure).
        exists (Π A B),(typ_lambda G Ann t A B da a b PAnn HR PA PB HNB Pt);exact HP.
      * exists A,da;rewrite (proj2 memory_erasure);auto.
    + eapply product_safe with (N:=A) (da:=quote A) (a:=a) (b:=b).
      * rewrite (proj2 memory_erasure);exact PA.
      * rewrite (proj2 memory_erasure);exact PB.
      * rewrite (proj2 memory_erasure);exact (proj2 (quote_normal _ _ HNA)).
      * exact SA.
      * exact SB.
  - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR HE R HP.
    pose proof (type_normal _ _ _ _ Pu) as HNA.
    pose proof (type_normal _ _ _ _ Pf) as HNP;apply andb_true_iff in HNP as [_ HNB].
    pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNU.
    assert (HA : allowance PA<=R) by (rewrite (normal_zero _ _ _ _ PA HNA);lia).
    assert (HB : allowance PB<=R) by (rewrite (normal_zero _ _ _ _ PB HNB);lia).
    assert (HC : allowance PC<=R) by (rewrite (normal_zero _ _ _ _ PC HNC);lia).
    assert (HUN : allowance PUN<=R) by (rewrite (normal_zero _ _ _ _ PUN HNU);lia).
    assert (HF : allowance Pf<=R) by (cbn [allowance] in HP;lia).
    assert (HU : allowance Pu<=R) by (cbn [allowance] in HP;lia).
    cbn [typing_memory];apply safe_keep.
    + apply safe_keep;[|apply IHUN,HUN];split;[|split;[apply IHf,HF|apply IHu,HU]].
      cbn [erase];rewrite !(proj2 memory_erasure).
      exists C,(typ_application G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR HE);exact HP.
    + apply safe_keep;[apply IHC,HC|].
      eapply product_safe with (N:=A) (da:=quote A) (a:=a) (b:=b).
      * rewrite (proj2 memory_erasure);exact PA.
      * rewrite (proj2 memory_erasure);exact PB.
      * rewrite (proj2 memory_erasure);exact (proj2 (quote_normal _ _ HNA)).
      * apply IHA,HA.
      * apply IHB,HB.
Qed.

Corollary complete_normal n (G : Ctx nat n) t T (P : typ G t T) R :
  allowance P<=R -> memory_normal (memory_rounds (S R) (typing_memory P))=true.
Proof. intro H;apply (NormalizedMemoryDescent.rounds_normal _ _ _ G),(proj2 allowance_memory _ _ _ _ P _ H). Qed.

Theorem complete_descendant n (G : Ctx nat n) t T (P : typ G t T) R m :
  allowance P<=R -> memory_reduces n (typing_memory P) m ->
  memory_nodes m<=tower (S R) (2*memory_nodes (typing_memory P)+2).
Proof.
  intros HP HM;pose proof (normal_form_bounds_reduct _ _ _ _
    (memory_rounds_reduces _ (S R) (typing_memory P)) (complete_normal _ _ _ _ P _ HP) HM) as Hb.
  eapply Nat.le_trans;[exact Hb|apply memory_rounds_nodes].
Qed.

End NormalizedAllowanceFields.
Print Assumptions NormalizedAllowanceFields.allowance_memory.
Print Assumptions NormalizedAllowanceFields.complete_normal.
Print Assumptions NormalizedAllowanceFields.complete_descendant.
