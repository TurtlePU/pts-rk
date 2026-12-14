(** The EXISTING complete auxiliary typing memory satisfies the independent
    invariant. Its syntax, field coverage and pruning representation are reused. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeClassifier NormalizedTypeReduction
  NormalizedGradeSupport NormalizedRedexAllowance PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryConfluence PositiveNormalizationMemoryBounds
  NormalizedMemorySafety NormalizedMemoryDescent NormalizedTypingMemory.

Module NormalizedMemoryFields.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeClassifier.NormalizedTypeClassifier NormalizedTypeReduction.NormalizedTypeReduction
  NormalizedGradeSupport.NormalizedGradeSupport NormalizedRedexAllowance.NormalizedRedexAllowance
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  NormalizedMemorySafety.NormalizedMemorySafety NormalizedMemoryDescent.NormalizedMemoryDescent
  NormalizedTypingMemory.NormalizedTypingMemory.

Theorem normal_zero : forall n (G : Ctx nat n) t T (P : typ G t T),
  normalb t=true -> allowance P=0.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G->True) /\
    (forall n (G : Ctx nat n) t T (P : typ G t T),normalb t=true -> allowance P=0)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros;reflexivity.
    - intros;reflexivity.
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB HN.
      apply andb_true_iff in HN as [HA HB];cbn [allowance];now rewrite (IHAnn HA),(IHB HB).
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt HN.
      apply andb_true_iff in HN as [HA HB];cbn [allowance];now rewrite (IHAnn HA),(IHt HB).
    - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR HE HN.
      cbn [normalb] in HN;repeat rewrite andb_true_iff in HN;destruct HN as [[HF HU] HL].
      apply negb_true_iff in HL;cbn [allowance];now rewrite (IHf HF),(IHu HU),HL.
  }
  exact (proj2 H).
Qed.

Lemma normal_embed n (G : Ctx nat n) t T (P : typ G t T) R :
  normalb t=true -> Safe (embed t) G R.
Proof. intro HN;apply (safe_embed _ _ _ _ P);rewrite (normal_zero _ _ _ _ P HN);lia. Qed.

Lemma sort_safe n (G : Ctx nat n) i R (W : wf G) : Safe (MSort i) G R.
Proof. split;[exists (𝓤 0),(typ_sort G i W);cbn [allowance];lia|exact I]. Qed.

Lemma variable_safe n (G : Ctx nat n) i R (W : wf G) : Safe (MVar i) G R.
Proof. split;[exists (G !! i),(typ_variable G i W);cbn [allowance];lia|exact I]. Qed.

Lemma product_safe n (G : Ctx nat n) A B N da a b R
  (PA : typ G (erase A) (𝓤 a)) (PB : typ (G & N) (erase B) (𝓤 b)) :
  readN (erase A) da=Some N -> Safe A G R -> Safe B (G & N) R -> Safe (MPi A B) G R.
Proof.
  intros ER HA HB;split.
  - exists (𝓤 (Nat.max (S a) b)),(typ_product G (erase A) (erase B) N da a b PA ER PB).
    pose proof (bound_any _ _ _ _ _ PA (safe_bound _ _ _ _ HA)).
    pose proof (bound_any _ _ _ _ _ PB (safe_bound _ _ _ _ HB));cbn [allowance];lia.
  - exists N,da;auto.
Qed.

Theorem fields_safe :
  (forall n (G : Ctx nat n) (W : wf G) R,
    wf_supported R W -> Safe (context_memory W) G R) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T) R,
    typ_supported R P -> Safe (typing_memory P) G R).
Proof.
  apply judgment_induction.
  - intros R _;apply sort_safe;exact wf_empty.
  - intros n G A a PA IH HA R [Ha HP];cbn [context_memory];apply safe_keep.
    + apply sort_safe;exact (wf_extend G A a PA HA).
    + apply (safe_weakened _ _ _ _ _ _ PA HA),(IH _ HP).
  - intros n G i W IH R [Hi HW];cbn [typing_memory];apply safe_keep.
    + apply safe_keep;[apply sort_safe;exact W|apply IH,HW].
    + apply sort_safe;exact W.
  - intros n G i W IH R HW;cbn [typing_memory];apply safe_keep.
    + apply safe_keep;[apply variable_safe;exact W|apply IH,HW].
    + destruct (lookup_classifier n G W i) as [a PA].
      apply (normal_embed _ _ _ _ PA);exact (proj1 judgment_normality _ _ W i).
  - intros n G Ann B A da a b PAnn IHAnn HR PB IHB R [Hab [HA HB]].
    pose proof (IHAnn _ HA) as SA;pose proof (IHB _ HB) as SB.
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
  - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt R
      [Hab [HAnn [HA [HB Ht]]]].
    pose proof (IHAnn _ HAnn) as SAnn;pose proof (IHA _ HA) as SA.
    pose proof (IHB _ HB) as SB;pose proof (IHt _ Ht) as St.
    pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
    cbn [typing_memory];apply safe_keep.
    + split.
      * cbn [erase];rewrite !(proj2 memory_erasure).
        exists (Π A B),(typ_lambda G Ann t A B da a b PAnn HR PA PB HNB Pt).
        cbn [allowance];pose proof (supported_allowance _ _ _ _ PAnn _ HAnn).
        pose proof (supported_allowance _ _ _ _ Pt _ Ht);lia.
      * exists A,da;rewrite (proj2 memory_erasure);auto.
    + eapply product_safe with (N:=A) (da:=quote A) (a:=a) (b:=b).
      * rewrite (proj2 memory_erasure);exact PA.
      * rewrite (proj2 memory_erasure);exact PB.
      * rewrite (proj2 memory_erasure);exact (proj2 (quote_normal _ _ HNA)).
      * exact SA.
      * exact SB.
  - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR HE R
      [Hab [Hf [Hu [HUN [HA [HB HC]]]]]].
    pose proof (IHf _ Hf) as Sf;pose proof (IHu _ Hu) as Su;pose proof (IHUN _ HUN) as SUN.
    pose proof (IHA _ HA) as SA;pose proof (IHB _ HB) as SB;pose proof (IHC _ HC) as SC.
    cbn [typing_memory];apply safe_keep.
    + apply safe_keep;[|exact SUN];split;[|split;assumption].
      cbn [erase];rewrite !(proj2 memory_erasure).
      exists C,(typ_application G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR HE).
      cbn [allowance];pose proof (supported_allowance _ _ _ _ Pf _ Hf).
      pose proof (supported_allowance _ _ _ _ Pu _ Hu);destruct (isLambda f);lia.
    + apply safe_keep;[exact SC|].
      eapply product_safe with (N:=A) (da:=quote A) (a:=a) (b:=b).
      * rewrite (proj2 memory_erasure);exact PA.
      * rewrite (proj2 memory_erasure);exact PB.
      * rewrite (proj2 memory_erasure);exact (proj2 (quote_normal _ _ (type_normal _ _ _ _ Pu))).
      * exact SA.
      * exact SB.
Qed.

Theorem fields_memory_normal n (G : Ctx nat n) t T (P : typ G t T) R :
  typ_supported R P -> memory_normal (memory_rounds (S R) (typing_memory P))=true.
Proof.
  intro HP;apply (NormalizedMemoryDescent.rounds_normal _ _ _ G),(proj2 fields_safe _ _ _ _ P _ HP).
Qed.

Theorem fields_descendant n (G : Ctx nat n) t T (P : typ G t T) R m :
  typ_supported R P -> memory_reduces n (typing_memory P) m ->
  memory_nodes m<=tower (S R) (2*memory_nodes (typing_memory P)+2).
Proof.
  intros HP HM;pose proof (normal_form_bounds_reduct _ _ _ _
    (memory_rounds_reduces _ (S R) (typing_memory P)) (fields_memory_normal _ _ _ _ P _ HP) HM) as Hb.
  eapply Nat.le_trans;[exact Hb|apply memory_rounds_nodes].
Qed.

End NormalizedMemoryFields.
Print Assumptions NormalizedMemoryFields.normal_zero.
Print Assumptions NormalizedMemoryFields.fields_safe.
Print Assumptions NormalizedMemoryFields.fields_memory_normal.
Print Assumptions NormalizedMemoryFields.fields_descendant.
