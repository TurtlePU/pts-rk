(** Hereditary replacement preserves coverage of every actual normal output
    witness. The memory supplying the bound is the substituted input memory;
    neither expanded output proof size nor output grades set the pass count. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Arith.Wf_nat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds
  MemoryPruning MemoryFieldCoverage MemoryNormalCoverage MemoryNormalResults
  PositiveNormalizationReadback PositiveNormalizationReadbackWorkers NormalizationReadbackScripts
  NormalFormAlgebra NormalTypeSubstitutionReadback NormalizedTypeJudgments NormalizedTypeStructure
  NormalTypeEnvironments NormalizedHereditarySubstitution NormalizedMemorySafety
  NormalizedMemorySubstitution NormalizedMemoryDescent TypingMemoryCarrier
  NormalizedTypingMemory NormalizedLeanMemory NormalizedLeanOperations NormalizedLeanSafety NormalizedLeanEnvironments.
Module NormalizedLeanCoverage.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryFieldCoverage.MemoryFieldCoverage MemoryNormalCoverage.MemoryNormalCoverage
  MemoryNormalResults.MemoryNormalResults
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalFormAlgebra.NormalFormAlgebra
  NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalTypeEnvironments.NormalTypeEnvironments NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalizedMemorySafety.NormalizedMemorySafety NormalizedMemorySubstitution.NormalizedMemorySubstitution
  NormalizedMemoryDescent.NormalizedMemoryDescent TypingMemoryCarrier.TypingMemoryCarrier
  NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanOperations.NormalizedLeanOperations
  NormalizedLeanSafety.NormalizedLeanSafety NormalizedLeanEnvironments.NormalizedLeanEnvironments.

Definition CoverageSpec r {k} (G:Ctx nat k) t T (P:typ G t T) : Prop :=
  normalb t=true -> forall n (D:Ctx nat n) sigma mu,
  wf D -> Environment r G D sigma -> (forall i,erase (mu i)=sigma i) ->
  (forall i,Safe (mu i) D 0) -> CoveredImages r G D sigma mu ->
  forall v V (Q:typ D v V),replace_nf r t sigma=Some v ->
  covers (canonical Q) (memory_rounds (S r) (memory_replace mu (lean P))).
Definition Coverage r : Prop :=forall k (G:Ctx nat k) t T (P:typ G t T),CoverageSpec r G t T P.

Theorem coverage_step r : (forall q,q<r -> Coverage q) -> Coverage r.
Proof.
  intro Lower.
  assert (H:(forall k (G:Ctx nat k),wf G->True) /\
    (forall k (G:Ctx nat k) t T (P:typ G t T),CoverageSpec r G t T P)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros k G i W IW HN n D sigma mu WD E HE HS HC v V Q EV.
      change (Some (𝓤 i)=Some v) in EV;injection EV as EV;subst v.
      rewrite (canonical_unique _ _ _ _ _ Q (typ_sort D i WD)).
      change (@covers n (Keep (MSort i) (MSort 0)) (memory_rounds (S r) (Keep (MSort i) (MSort 0)))).
      rewrite normal_rounds by reflexivity;apply reflexive.
    - intros k G i W IW HN n D sigma mu WD E HE HS HC v V Q EV.
      change (Some (sigma i)=Some v) in EV;injection EV as EV;subst v.
      exact (HC i V Q).
    - intros k G Ann B A da a b PAnn IHAnn HR PB IHB HN n D sigma mu WD E HE HS HC v V Q EV.
      apply andb_true_iff in HN as [HAnn HB].
      assert (Ann=A) by (eapply normal_read_identity;eassumption);subst A.
      destruct (sorted_replacement r _ _ _ _ PAnn HAnn _ D sigma WD E) as [A' [EA [HA' [PA']]]].
      pose (EL:=lifted_environment _ _ _ _ _ _ _ _ _ E PAnn HAnn EA PA').
      pose (WL:=wf_extend D A' a PA' HA').
      pose (HEL:=transpose_erasure _ _ mu sigma HE).
      pose (HSL:=lifted_memories _ _ _ mu D A' a PA' HA' HS).
      pose (HCL:=lifted_coverage _ _ _ _ _ _ _ _ _ _ PAnn PA' HAnn HA' E EA HE HS HC).
      destruct (sorted_replacement r _ _ _ _ PB HB _ _ _ WL EL) as [B' [EB [HB' [PB']]]].
      change (match replace_nf r Ann sigma,replace_nf r B (transpose sigma) with
        Some x,Some y=>Some (Π x y)|_,_=>None end=Some v) in EV.
      rewrite EA,EB in EV;injection EV as EV;subst v.
      pose (Out:=typ_product D A' B' A' (quote A') a b PA' (proj2 (quote_normal _ _ HA')) PB').
      rewrite (canonical_unique _ _ _ _ _ Q Out);unfold Out.
      change (covers (Keep (MPi (canonical PA') (canonical PB'))
        (Keep (MSort (Nat.max (S a) b)) (memory_pass (embed A'))))
        (memory_rounds (S r) (Keep (MPi (memory_replace mu (lean PAnn))
          (memory_replace (memory_transpose mu) (lean PB)))
          (Keep (MSort (Nat.max (S a) b)) (memory_replace mu (embed Ann)))))).
      rewrite rounds_keep,rounds_pi,rounds_keep.
      apply cover_keep.
      + apply cover_pi;[exact (IHAnn HAnn _ _ _ _ WD E HE HS HC _ _ PA' EA)|
          exact (IHB HB _ _ _ _ WL EL HEL HSL HCL _ _ PB' EB)].
      + apply cover_keep;[rewrite normal_rounds by reflexivity;apply reflexive|].
        rewrite normal_pass by (rewrite embedded_normal;exact HA').
        pose proof (embedded_replaced_normal _ _ _ _ _ _ _ PAnn _ _ HAnn WD E HE HS) as HM.
        rewrite (replaced_erasure _ _ _ _ _ _ _ _ HAnn (environment_normal _ _ _ _ E) HE EA HM).
        apply cover_pruned,MemoryPruning.MemoryPruning.embedded_erasure.
    - intros k G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt HN n D sigma mu WD E HE HS HC v V Q EV.
      apply andb_true_iff in HN as [HAnn Ht].
      assert (Ann=A) by (eapply normal_read_identity;eassumption);subst A.
      destruct (sorted_replacement r _ _ _ _ PA HAnn _ D sigma WD E) as [A' [EA [HA' [PA']]]].
      pose (EL:=lifted_environment _ _ _ _ _ _ _ _ _ E PA HAnn EA PA').
      pose (WL:=wf_extend D A' a PA' HA').
      pose (HEL:=transpose_erasure _ _ mu sigma HE).
      pose (HSL:=lifted_memories _ _ _ mu D A' a PA' HA' HS).
      pose (HCL:=lifted_coverage _ _ _ _ _ _ _ _ _ _ PA PA' HAnn HA' E EA HE HS HC).
      destruct (sorted_replacement r _ _ _ _ PB HNB _ _ _ WL EL) as [B' [EB [HB' [PB']]]].
      destruct (hereditary r _ _ _ _ Pt Ht _ _ _ WL EL) as [t' [T' [Et [ET [[Pt'] Hhead]]]]].
      rewrite EB in ET;injection ET as ET;subst T'.
      change (match replace_nf r Ann sigma,replace_nf r t (transpose sigma) with
        Some x,Some y=>Some (lam x y)|_,_=>None end=Some v) in EV.
      rewrite EA,Et in EV;injection EV as EV;subst v.
      pose (Out:=typ_lambda D A' t' A' B' (quote A') a b PA'
        (proj2 (quote_normal _ _ HA')) PA' PB' HB' Pt').
      rewrite (canonical_unique _ _ _ _ _ Q Out);unfold Out.
      change (covers (Keep (MLam (canonical PA') (canonical Pt')) (MPi (canonical PA') (canonical PB')))
        (memory_rounds (S r) (Keep (MLam (memory_replace mu (lean PAnn))
          (memory_replace (memory_transpose mu) (lean Pt)))
          (MPi (memory_replace mu (lean PA)) (memory_replace (memory_transpose mu) (lean PB)))))).
      rewrite rounds_keep,rounds_lam,rounds_pi;apply cover_keep.
      + apply cover_lam;[exact (IHAnn HAnn _ _ _ _ WD E HE HS HC _ _ PA' EA)|
          exact (IHt Ht _ _ _ _ WL EL HEL HSL HCL _ _ Pt' Et)].
      + apply cover_pi;[exact (IHA HAnn _ _ _ _ WD E HE HS HC _ _ PA' EA)|
          exact (IHB HNB _ _ _ _ WL EL HEL HSL HCL _ _ PB' EB)].
    - intros k G f u A B C du UN a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC
        HN n D sigma mu WD E HE HS HC v V Q EV.
      change (normalb f && normalb u && negb (isLambda f)=true) in HN.
      repeat rewrite andb_true_iff in HN;destruct HN as [[Hf Hu] Hnf];apply negb_true_iff in Hnf.
      assert (u=UN) by (eapply normal_read_identity;eassumption);subst UN.
      pose proof (type_normal _ _ _ _ PU) as HA.
      pose proof (type_normal _ _ _ _ PF) as HP;apply andb_true_iff in HP as [_ HB].
      destruct (sorted_replacement r _ _ _ _ PA HA _ D sigma WD E) as [A' [EA [HA' [PA']]]].
      pose (EL:=lifted_environment _ _ _ _ _ _ _ _ _ E PA HA EA PA').
      pose (WL:=wf_extend D A' a PA' HA').
      pose (HEL:=transpose_erasure _ _ mu sigma HE).
      pose (HSL:=lifted_memories _ _ _ mu D A' a PA' HA' HS).
      pose (HCL:=lifted_coverage _ _ _ _ _ _ _ _ _ _ PA PA' HA HA' E EA HE HS HC).
      destruct (sorted_replacement r _ _ _ _ PB HB _ _ _ WL EL) as [B' [EB [HB' [PB']]]].
      destruct (hereditary r _ _ _ _ PF Hf _ _ _ WD E) as [F [FT [EF [EFT [[PF'] HFhead]]]]].
      change (match replace_nf r A sigma,replace_nf r B (transpose sigma) with
        Some x,Some y=>Some (Π x y)|_,_=>None end=Some FT) in EFT.
      rewrite EA,EB in EFT;injection EFT as EFT;subst FT.
      destruct (hereditary r _ _ _ _ PU Hu _ _ _ WD E) as [U [UT [EU [EUT [[PU'] HUhead]]]]].
      rewrite EA in EUT;injection EUT as EUT;subst UT.
      pose proof (replacement_normal _ _ _ _ _ _ Hf (environment_normal _ _ _ _ E) EF) as HFN.
      pose proof (replacement_normal _ _ _ _ _ _ Hu (environment_normal _ _ _ _ E) EU) as HUN.
      pose proof (IHF Hf _ _ _ _ WD E HE HS HC _ _ PF' EF) as HCF.
      pose proof (IHU Hu _ _ _ _ WD E HE HS HC _ _ PU' EU) as HCU.
      assert (HCore:memory_normal (memory_rounds (S r)
        (MApp (memory_replace mu (lean PF)) (memory_replace mu (lean PU))))=true).
      { pose (P:=typ_application G f u A B C du u a b dc PF PU PUN PA PB PC HNC HR EC).
        assert (HN:normalb (app f u)=true) by (cbn [normalb];rewrite Hf,Hu,Hnf;reflexivity).
        pose proof (replaced_normal r _ _ _ _ _ _ P mu HN WD
          (environment_ext _ _ _ _ _ _ _ HE E) HS) as HM.
        cbn [P lean memory_replace] in HM;repeat rewrite rounds_keep in HM.
        cbn [memory_normal] in HM;repeat rewrite andb_true_iff in HM;tauto. }
      change (match replace_nf r f sigma,replace_nf r u sigma with
        Some x,Some y=>apply_nf r _ x y|_,_=>None end=Some v) in EV.
      rewrite EF,EU in EV.
      destruct (isLambda F) eqn:HFL.
      + destruct (product_grade_bound _ _ _ _ _ _ _ (HFhead Hnf eq_refl) HA PA PB) as [Har Hbr].
        destruct r as [|q];[lia|].
        destruct F;try discriminate HFL.
        apply andb_true_iff in HFN as [HAnn Hbody].
        dependent elimination PF' as [typ_lambda D F1 F2 A' B' da' a' b' PAnn' ERAnn' PAN' PBN' HBN' Pbody].
        assert (F1=A') by (eapply normal_read_identity;eassumption);subst F1.
        pose (ES:=single_environment q _ D A' U a PA' HA' PU' HUN ltac:(lia)).
        pose (mus:=single_memory (canonical PU')).
        pose (HES:=single_erasure _ _ _ _ PU' HUN).
        pose (HSS:=single_safe _ _ _ _ PU' HUN).
        pose (HCS:=single_coverage q _ _ A' _ PU' HUN).
        change (subst_nf q 0 _ F2 U=Some v) in EV;rewrite subst_nf_replace in EV.
        pose proof (Lower q (Nat.lt_succ_diag_r q) _ _ _ _ Pbody Hbody _ D _ mus WD ES HES HSS HCS _ _ Q EV) as HCB.
        pose (NB:=memory_rounds (S q) (memory_subst (lean Pbody) (canonical PU'))).
        assert (HNB:memory_normal NB=true).
        { exact (replaced_normal q _ _ _ _ _ _ Pbody mus Hbody WD
            (environment_ext _ _ _ _ _ _ _ HES ES) HSS). }
        assert (HRB:memory_reduces _ (memory_subst (canonical Pbody) (canonical PU')) NB).
        { apply (reaches_normal _ (memory_subst (lean Pbody) (canonical PU')) NB).
          - apply memory_rounds_reduces.
          - exact HNB.
          - apply reduction_replaced,pass_reduces. }
        cbn [lean memory_replace];repeat rewrite rounds_keep.
        eapply cover_trans.
        * eapply beta_result;[exact HCF|exact HCU|exact HCore| | | |exact HRB|exact HNB|exact HCB].
          -- apply canonical_normal,HAnn.
          -- change (memory_normal (canonical PAN') && memory_normal (canonical PBN')=true).
             apply andb_true_iff;split;[apply canonical_normal,HAnn|apply canonical_normal,HBN'].
          -- apply canonical_normal,HUN.
        * apply cover_pruned;repeat apply MemoryPruning.MemoryPruning.prune_drop;
            apply MemoryPruning.MemoryPruning.reflexive.
      + destruct (sorted_replacement r _ _ _ _ PC HNC _ D sigma WD E) as [C' [EC' [HC' [PC']]]].
        destruct (naturality_exists r r r _ _ B u C dc sigma C' B' U HB Hu
          (environment_normal _ _ _ _ E) EC EC' EB EU) as [e [Ee Ebound]].
        rewrite (apply_neutral _ _ _ _ HFL) in EV;injection EV as EV;subst v.
        pose (Out:=typ_application D F U A' B' C' (quote U) U a b e PF' PU' PU' PA' PB' PC'
          HC' (proj2 (quote_normal _ _ HUN)) Ee).
        rewrite (canonical_unique _ _ _ _ _ Q Out);unfold Out.
        change (covers (Keep (Keep (memory_apply (canonical PF') (canonical PU')) (canonical PU'))
          (Keep (canonical PC') (MPi (canonical PA') (canonical PB'))))
          (memory_rounds (S r) (Keep (Keep (MApp (memory_replace mu (lean PF))
            (memory_replace mu (lean PU))) (memory_replace mu (lean PUN)))
            (Keep (memory_replace mu (lean PC)) (MPi (memory_replace mu (lean PA))
              (memory_replace (memory_transpose mu) (lean PB))))))).
        repeat rewrite rounds_keep;rewrite rounds_pi;apply cover_keep.
        * apply cover_keep.
          -- apply (application_result _ _ _ _ _ _ _ HCF HCU HCore);[apply apply_reduces|].
             apply normal_neutral_application;[apply canonical_normal,HFN|apply canonical_normal,HUN|].
             rewrite canonical_erasure by exact HFN;exact HFL.
          -- exact (IHUN Hu _ _ _ _ WD E HE HS HC _ _ PU' EU).
        * apply cover_keep;[exact (IHC HNC _ _ _ _ WD E HE HS HC _ _ PC' EC')|].
          apply cover_pi;[exact (IHA HA _ _ _ _ WD E HE HS HC _ _ PA' EA)|
            exact (IHB HB _ _ _ _ WL EL HEL HSL HCL _ _ PB' EB)].
  }
  exact (proj2 H).
Qed.

Theorem coverage r : Coverage r.
Proof. induction r using lt_wf_ind;apply coverage_step,H. Qed.

Theorem bounded_fields r k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T)
  sigma mu (WD:wf D) B M K v V (Q:typ D v V) :
  normalb t=true -> Environment r G D sigma -> (forall i,erase (mu i)=sigma i) ->
  (forall i,Safe (mu i) D 0) -> CoveredImages r G D sigma mu ->
  context_fields WD<=B -> memory_nodes (lean P)<=M -> 1<=K ->
  (forall i,memory_nodes (mu i)<=K) -> replace_nf r t sigma=Some v ->
  typing_fields Q<=Nat.max B (tower (S r) (2*(M*K)+2)).
Proof.
  intros HN E HE HS HC HB HM HK HI EV.
  pose proof (replacement_normal _ _ _ _ _ _ HN (environment_normal _ _ _ _ E) EV) as HV.
  apply (canonical_complete _ _ _ _ Q WD _ HV);[lia|].
  eapply Nat.le_trans;[apply (field_bound _ _ _ (coverage r _ _ _ _ P HN _ _ _ _ WD E HE HS HC _ _ Q EV))|].
  eapply Nat.le_trans;[apply fields_nodes|].
  eapply Nat.le_trans;[|apply Nat.le_max_r].
  exact (replaced_bound _ _ _ _ _ _ _ P mu M K _ HN WD
    (environment_ext _ _ _ _ _ _ _ HE E) HS HM HK HI (memory_rounds_reduces _ _ _)).
Qed.

Corollary single_fields r n (G:Ctx nat n) A u a t T v V
  (PA:typ G A (𝓤 a)) (PU:typ G u A) (P:typ (G&A) t T) (Q:typ G v V) (W:wf G) :
  normalb A=true -> normalb u=true -> normalb t=true -> a<=r ->
  subst_nf r 0 n t u=Some v ->
  typing_fields Q<=Nat.max (context_fields W)
    (tower (S r) (2*(memory_nodes (lean P)*memory_nodes (canonical PU))+2)).
Proof.
  intros HA HU Ht Har EV;rewrite subst_nf_replace in EV.
  apply (bounded_fields r _ _ _ _ _ _ P (@push nat 0 n u) (single_memory (canonical PU)) W
    (context_fields W) (memory_nodes (lean P)) (memory_nodes (canonical PU)) _ _ Q Ht).
  - exact (single_environment _ _ _ _ _ _ PA HA PU HU Har).
  - apply single_erasure,HU.
  - apply single_safe,HU.
  - apply single_coverage,HU.
  - reflexivity.
  - reflexivity.
  - apply memory_nodes_positive.
  - intro i;dependent elimination i;cbn [single_memory fin_match memory_nodes];
      [reflexivity|apply memory_nodes_positive].
  - exact EV.
Qed.

End NormalizedLeanCoverage.
Print Assumptions NormalizedLeanCoverage.coverage.
Print Assumptions NormalizedLeanCoverage.bounded_fields.
Print Assumptions NormalizedLeanCoverage.single_fields.
