(** All auxiliary grades are bounded by retained sort literals and the
    ambient context. Original reduction preserves those literals, so a
    constant grade overhead replaces any bound by expanded reduct size. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Reduction.
From PTSrk.NormalizationComplexity Require Import Greedy Rank SortBounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedTypeJudgments
  NormalizedTypeStructure NormalizedTypeReduction NormalizedTypingMemory NormalizedLeanMemory
  NormalizedGradeSupport NormalizedSyntaxBounds MemoryLiteralBounds.
Module NormalizedLiteralSupport.
Import RankEstimate PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedSyntaxBounds.NormalizedSyntaxBounds MemoryLiteralBounds.MemoryLiteralBounds.

Lemma subject_literals n (G:Ctx nat n) t T (P:typ G t T):maxRankLiteral t<=literals (lean P).
Proof. pose proof (erased _ (lean P)) as H;rewrite lean_erasure in H;exact H. Qed.
Lemma type_literals n (G:Ctx nat n) t T (P:typ G t T):maxRankLiteral T<=literals (lean P).
Proof.
  assert (HE:erase (type_payload (lean P))=T).
  { destruct P;cbn [lean type_payload erase];rewrite ?erase_embed,?lean_erasure;reflexivity. }
  pose proof (erased _ (type_payload (lean P))) as HR;rewrite HE in HR.
  destruct P;cbn [lean type_payload literals] in *;lia.
Qed.

Theorem supported_literals :forall n (G:Ctx nat n) t T (P:typ G t T) R,
  typ_supported R P ->literals (lean P)<=R.
Proof.
  assert (H:(forall n (G:Ctx nat n),wf G->True) /\
    (forall n (G:Ctx nat n) t T (P:typ G t T) R,typ_supported R P ->literals (lean P)<=R)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros n G i W IH R [Hi HW];cbn [lean literals];lia.
    - intros n G i W IH R HW;cbn [lean literals];rewrite embedded.
      pose proof (proj1 NormalizedGradeSupport.NormalizedGradeSupport.supported_literals _ _ W R HW) as HG.
      pose proof (index_literal_bound G R HG i);lia.
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB R [Hab [HA HB]].
      pose proof (IHAnn R HA);pose proof (IHB R HB);pose proof (subject_literals _ _ _ _ PAnn).
      pose proof (readback_literals _ _ _ _ HR);cbn [lean literals];rewrite embedded;lia.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt R
        [Hab [HAnn [HA [HB Ht]]]].
      pose proof (IHAnn R HAnn);pose proof (IHA R HA);pose proof (IHB R HB);pose proof (IHt R Ht).
      cbn [lean literals];lia.
    - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR HE
        R [Hab [HF [HU [HUN [HA [HB HC]]]]]].
      pose proof (IHf R HF);pose proof (IHu R HU);pose proof (IHUN R HUN);
        pose proof (IHA R HA);pose proof (IHB R HB);pose proof (IHC R HC).
      cbn [lean literals];lia.
  }
  exact (proj2 H).
Qed.

Theorem supported_context_grades :
  (forall n (G:Ctx nat n) (W:wf G) R,wf_supported R W ->ContextGrades G R) /\
  (forall n (G:Ctx nat n) t T (P:typ G t T) R,typ_supported R P ->ContextGrades G R).
Proof.
  apply judgment_induction.
  - intros;apply context_grades_empty.
  - intros n G A a PA IH HNA R [Ha HP];eapply context_grades_extend;[apply IH,HP|exact PA|exact HNA|exact Ha].
  - intros n G i W IH R [Hi HW];apply IH,HW.
  - intros n G i W IH R HW;apply IH,HW.
  - intros n G Ann B A da a b PAnn IHAnn HR PB IHB R [Hab [HA HB]];apply IHAnn,HA.
  - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt R
      [Hab [HA HB]];apply IHAnn,HA.
  - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR HE
      R [Hab [HF HU]];apply IHf,HF.
Qed.

Theorem literal_support:forall n (G:Ctx nat n) t T (P:typ G t T) R,
  ContextLiterals G R ->ContextGrades G R ->literals (lean P)<=R ->typ_supported (S R) P.
Proof.
  assert (H:(forall n (G:Ctx nat n),wf G->True) /\
    (forall n (G:Ctx nat n) t T (P:typ G t T) R,
      ContextLiterals G R ->ContextGrades G R ->literals (lean P)<=R ->typ_supported (S R) P)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros n G i W IH R HG HCG HL;cbn [lean literals] in HL;cbn [typ_supported];split;[lia|].
      eapply (proj1 supported_mono);[|apply (proj1 normal_support);eassumption];lia.
    - intros n G i W IH R HG HCG HL;change (wf_supported (S R) W).
      eapply (proj1 supported_mono);[|apply (proj1 normal_support);eassumption];lia.
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB R HG HCG HL.
      pose proof (type_literals _ _ _ _ PAnn) as Ha;cbn [maxRankLiteral] in Ha.
      pose proof (readback_literals _ _ _ _ HR) as HLA;pose proof (subject_literals _ _ _ _ PAnn).
      cbn [lean literals] in HL;rewrite embedded in HL.
      destruct (readback_preserves _ _ _ _ _ _ PAnn HR) as [PAN].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
      assert (HG':ContextLiterals (G&A) R) by (split;[exact HG|lia]).
      assert (HCG':ContextGrades (G&A) R) by (eapply context_grades_extend;[exact HCG|exact PAN|exact HNA|lia]).
      cbn [typ_supported];split;[lia|];split;[apply IHAnn|apply IHB];assumption||lia.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt R HG HCG HL.
      pose proof (type_literals _ _ _ _ PA) as Ha;pose proof (type_literals _ _ _ _ PB) as Hb;
        cbn [maxRankLiteral] in Ha,Hb;pose proof (subject_literals _ _ _ _ PA) as HLA.
      cbn [lean literals] in HL;pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
      assert (HG':ContextLiterals (G&A) R) by (split;[exact HG|lia]).
      assert (HCG':ContextGrades (G&A) R) by (eapply context_grades_extend;[exact HCG|exact PA|exact HNA|lia]).
      cbn [typ_supported];split;[lia|];split;[apply IHAnn;assumption||lia|];split;
        [apply IHA;assumption||lia|];split;[apply IHB|apply IHt];assumption||lia.
    - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR HE
        R HG HCG HL.
      pose proof (type_literals _ _ _ _ PA) as Ha;pose proof (type_literals _ _ _ _ PB) as Hb;
        cbn [maxRankLiteral] in Ha,Hb;pose proof (subject_literals _ _ _ _ PA) as HLA.
      cbn [lean literals] in HL;pose proof (type_normal _ _ _ _ Pu) as HNA.
      assert (HG':ContextLiterals (G&A) R) by (split;[exact HG|lia]).
      assert (HCG':ContextGrades (G&A) R) by (eapply context_grades_extend;[exact HCG|exact PA|exact HNA|lia]).
      cbn [typ_supported];split;[lia|];split;[apply IHf;assumption||lia|];split;
        [apply IHu;assumption||lia|];split;[apply IHUN;assumption||lia|];split;
        [apply IHA;assumption||lia|];split;[apply IHB|apply IHC];assumption||lia.
  }
  exact (proj2 H).
Qed.

Theorem actual_support n (G:Ctx nat n) t T U (P:typ G t T) (Q:typ G t U) R:
  typ_supported R P ->typ_supported (S R) Q.
Proof.
  intro HP;apply literal_support.
  - exact (proj1 (proj2 NormalizedGradeSupport.NormalizedGradeSupport.supported_literals _ _ _ _ P R HP)).
  - exact (proj2 supported_context_grades _ _ _ _ P R HP).
  - rewrite (lean_unique _ _ _ _ _ Q P);apply supported_literals,HP.
Qed.
Theorem reduct_support n (G:Ctx nat n) t T (P:typ G t T) R u U (Q:typ G u U):
  typ_supported R P ->reduces_to nat n t u ->typ_supported (S R) Q.
Proof.
  intros HP HR;apply literal_support.
  - exact (proj1 (proj2 NormalizedGradeSupport.NormalizedGradeSupport.supported_literals _ _ _ _ P R HP)).
  - exact (proj2 supported_context_grades _ _ _ _ P R HP).
  - eapply Nat.le_trans;[exact (MemoryLiteralBounds.MemoryLiteralBounds.reduct _ _ _ HR _ _ _ P Q)|apply supported_literals,HP].
Qed.

Theorem classifier_grade n (G:Ctx nat n) t T (P:typ G t T) R r (Q:typ G T (𝓤 r)):
  typ_supported R P ->r<=R.
Proof.
  intro HP;destruct P as [n G i W|n G i W|
    n G Ann B A da a b PAnn HR PB|
    n G Ann body A B da a b PAnn HR PA PB HNB Pt|
    n G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR HE];cbn [typ_supported] in HP.
  - pose proof (grade_unique _ _ _ _ _ Q (typ_sort G 0 W));lia.
  - destruct (proj1 supported_context_grades _ _ W R HP i) as [a [Ha [PA]]].
    pose proof (grade_unique _ _ _ _ _ Q PA);lia.
  - pose proof (grade_unique _ _ _ _ _ Q (typ_sort G (Nat.max (S a) b) (context_of_typ PAnn)));lia.
  - pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
    pose (PP:=typ_product G A B A (quote A) a b PA (proj2 (quote_normal _ _ HA)) PB).
    pose proof (grade_unique _ _ _ _ _ Q PP);lia.
  - pose proof (grade_unique _ _ _ _ _ Q PC);lia.
Qed.
Theorem classifier_support n (G:Ctx nat n) t T (P:typ G t T) R r (Q:typ G T (𝓤 r)):
  typ_supported R P ->typ_supported R Q.
Proof.
  intro HP;destruct (proj2 NormalizedGradeSupport.NormalizedGradeSupport.supported_literals _ _ _ _ P R HP)
    as [HG [Ht HT]].
  pose proof (proj2 supported_context_grades _ _ _ _ P R HP) as HCG.
  pose proof (classifier_grade _ _ _ _ P R r Q HP) as Hr.
  apply (proj2 normal_support _ _ _ _ Q R);try assumption.
  - exact (type_normal _ _ _ _ P).
  - apply sort_classified;exact (context_of_typ P).
Qed.
End NormalizedLiteralSupport.
Print Assumptions NormalizedLiteralSupport.supported_context_grades.
Print Assumptions NormalizedLiteralSupport.literal_support.
Print Assumptions NormalizedLiteralSupport.actual_support.
Print Assumptions NormalizedLiteralSupport.reduct_support.
Print Assumptions NormalizedLiteralSupport.classifier_support.
