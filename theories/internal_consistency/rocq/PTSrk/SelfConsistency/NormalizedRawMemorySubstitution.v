(** Actual raw substitution outputs are covered by cleanup of the original
    substituted memory. Normal auxiliary premises use the existing composed
    readback coverage; the raw term and its annotations are unchanged. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction MemoryFieldCoverage
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizationScriptWorkers
  NormalFormAlgebra NormalTypeSubstitutionReadback NormalizedTypeJudgments NormalizedTypeStructure
  NormalizedTypeReduction NormalizedHereditarySubstitution NormalTypeEnvironments RawTypeSubstitution
  NormalizedLeanMemory NormalizedLeanOperations NormalizedLeanBudgets
  MemoryMetadataNormalization NormalizedRawMemory NormalizedRawMemoryEnvironments.
Module NormalizedRawMemorySubstitution.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction MemoryFieldCoverage.MemoryFieldCoverage
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalizationScriptWorkers.NormalizationScriptWorkers
  NormalFormAlgebra.NormalFormAlgebra NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalTypeEnvironments.NormalTypeEnvironments RawTypeSubstitution.RawTypeSubstitution
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanOperations.NormalizedLeanOperations
  NormalizedLeanBudgets.NormalizedLeanBudgets MemoryMetadataNormalization.MemoryMetadataNormalization
  NormalizedRawMemory.NormalizedRawMemory NormalizedRawMemoryEnvironments.NormalizedRawMemoryEnvironments.

Definition CoverageSpec {k} (G:Ctx nat k) t T (P:typ G t T):Prop:=
  forall r R n (D:Ctx nat n) sigma tau ds mu nu (WD:wf D),
  MemoryEnvironment r R G D sigma tau ds mu nu ->RawCoveredImages G D sigma mu ->
  forall M,cleanup (memory_replace mu (lean P)) M ->
  exists V,replace_nf r T tau=Some V /\
    exists Q:typ D (replace sigma t) V,covers (raw Q) M.

Theorem covered_exists:forall k (G:Ctx nat k) t T (P:typ G t T),CoverageSpec G t T P.
Proof.
  assert (H:(forall k (G:Ctx nat k),wf G->True) /\
    (forall k (G:Ctx nat k) t T (P:typ G t T),CoverageSpec G t T P)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros k G i W IW r R n D sigma tau ds mu nu WD E HI M HM.
      cbn [lean memory_replace] in HM.
      destruct (keep_inv _ _ _ _ HM) as [N [Z [-> [HN [HZ HZN]]]]].
      rewrite (sort_inv _ _ _ HN),<-(normal_reduces_equal _ (MSort 0) _ eq_refl HZ).
      exists (𝓤 0);split;[reflexivity|];exists (typ_sort D i WD).
      apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive.
    - intros k G i W IW r R n D sigma tau ds mu nu WD E HI M HM.
      destruct (raw_environment_typed _ _ _ _ _ _ (raw_environment _ _ _ _ _ _ _ _ _ E) i)
        as [V [EV [Q]]].
      exists V;split;[exact EV|];exists Q;apply HI,HM.
    - intros k G Ann B A da a b PAnn IHAnn HR PB IHB r R n D sigma tau ds mu nu WD E HI M HM.
      cbn [lean memory_replace] in HM.
      destruct (keep_inv _ _ _ _ HM) as [MCore [MT [-> [HMCore [HMT HMTN]]]]].
      destruct (pi_inv _ _ _ _ HMCore) as [MAnn [MB [-> [HMAnn HMB]]]].
      destruct (normal_keep_parts _ _ _ _ HMT HMTN) as [MS [MA [-> [HMS [HMSN [HMA HMAN]]]]]].
      pose proof (normal_reduces_equal _ (MSort (Nat.max (S a) b)) _ eq_refl HMS) as ES;subst MS.
      pose (ER:=raw_environment _ _ _ _ _ _ _ _ _ E).
      pose (EN:=normalized_environment _ _ _ _ _ _ ER).
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
      destruct (readback_preserves _ _ _ _ _ _ PAnn HR) as [PN].
      destruct (sorted_replacement r _ _ _ _ PN HA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
      pose (WL:=wf_extend D A' a PA' HA').
      pose (EL:=lifted_environment_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ PN PA' E HA HA' EA).
      pose (HIL:=lifted_coverage _ _ _ _ _ _ _ _ _ _ _ _ _ _ PN PA' HA HA' E EA HI).
      destruct (IHAnn r R _ _ _ _ _ _ _ WD E HI MAnn HMAnn) as [V [EV [PAnn' HAnn']]].
      change (Some (𝓤 a)=Some V) in EV;injection EV as EV;subst V.
      destruct (IHB r R _ _ _ _ _ _ _ WL EL HIL MB HMB) as [V [EV [PB' HB']]].
      change (Some (𝓤 b)=Some V) in EV;injection EV as EV;subst V.
      exists (𝓤 (Nat.max (S a) b));split;[reflexivity|].
      exists (typ_product D (replace sigma Ann) (replace (transpose sigma) B) A'
        (transported_script r da Ann sigma ds) a b PAnn'
        (transported_readback _ _ _ _ _ _ _ _ _ _ HR (raw_environment_reads _ _ _ _ _ _ ER) EA) PB').
      cbn [replace];rewrite raw_product;apply cover_keep;[apply cover_pi;assumption|].
      apply cover_keep;[apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive|].
      exact (embedded_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ E HA EA HMA HMAN).
    - intros k G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt r R n D sigma tau ds mu nu WD E HI M HM.
      cbn [lean memory_replace] in HM.
      destruct (keep_inv _ _ _ _ HM) as [MCore [MT [-> [HMCore [HMT HMTN]]]]].
      destruct (lam_inv _ _ _ _ HMCore) as [MAnn [Mt [-> [HMAnn HMt]]]].
      destruct (normal_pi_parts _ _ _ _ HMT HMTN) as [MA [MB [-> [HMA [HMAN [HMB HMBN]]]]]].
      pose (ER:=raw_environment _ _ _ _ _ _ _ _ _ E);pose (EN:=normalized_environment _ _ _ _ _ _ ER).
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
      destruct (sorted_replacement r _ _ _ _ PA HA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
      pose (WL:=wf_extend D A' a PA' HA').
      pose (EL:=lifted_environment_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ PA PA' E HA HA' EA).
      pose (ERL:=raw_environment _ _ _ _ _ _ _ _ _ EL);pose (ENL:=normalized_environment _ _ _ _ _ _ ERL).
      pose (HIL:=lifted_coverage _ _ _ _ _ _ _ _ _ _ _ _ _ _ PA PA' HA HA' E EA HI).
      destruct (sorted_replacement r _ _ _ _ PB HNB _ _ _ WL ENL) as [B' [EB [HB' [PB']]]].
      assert (HPA:covers (canonical PA') MA).
      { exact (composed_result r R k n G D A (𝓤 a) A (𝓤 a) PA PA sigma tau ds mu nu (quote A) A' (𝓤 a) PA' WD MA
          E (proj2 (quote_normal _ _ HA)) EA HMA HMAN). }
      assert (HPB:covers (canonical PB') MB).
      { exact (composed_result r R (S k) (S n) (G&A) (D&A') B (𝓤 b) B (𝓤 b) PB PB
          (transpose sigma) (transpose tau) (lift_scripts ds) (memory_transpose mu) (memory_transpose nu)
          (quote B) B' (𝓤 b) PB' WL MB EL (proj2 (quote_normal _ _ HNB)) EB HMB HMBN). }
      destruct (IHAnn r R _ _ _ _ _ _ _ WD E HI MAnn HMAnn) as [V [EV [PAnn' HAnn']]].
      change (Some (𝓤 a)=Some V) in EV;injection EV as EV;subst V.
      destruct (IHt r R _ _ _ _ _ _ _ WL EL HIL Mt HMt) as [V [EV [Pt' Ht']]].
      rewrite EB in EV;injection EV as EV;subst V.
      assert (ET:replace_nf r (Π A B) tau=Some (Π A' B')) by
        (change (match replace_nf r A tau,replace_nf r B (transpose tau) with Some x,Some y=>Some (Π x y)|_,_=>None end=Some (Π A' B'));now rewrite EA,EB).
      exists (Π A' B');split;[exact ET|].
      exists (typ_lambda D (replace sigma Ann) (replace (transpose sigma) t) A' B'
        (transported_script r da Ann sigma ds) a b PAnn'
        (transported_readback _ _ _ _ _ _ _ _ _ _ HR (raw_environment_reads _ _ _ _ _ _ ER) EA) PA' PB' HB' Pt').
      cbn [replace];rewrite raw_lambda;apply cover_keep;[apply cover_lam|apply cover_pi];assumption.
    - intros k G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC
        r R n D sigma tau ds mu nu WD E HI M HM.
      cbn [lean memory_replace] in HM.
      destruct (keep_inv _ _ _ _ HM) as [MCore [MT [-> [HMCore [HMT HMTN]]]]].
      destruct (keep_inv _ _ _ _ HMCore) as [MApp0 [MUN [-> [HMApp [HMUN HMUNN]]]]].
      destruct (app_inv _ _ _ _ HMApp) as [Mf [Mu [-> [HMf HMu]]]].
      destruct (normal_keep_parts _ _ _ _ HMT HMTN) as [MC [MAB [-> [HMC [HMCN [HMAB HMABN]]]]]].
      destruct (normal_pi_parts _ _ _ _ HMAB HMABN) as [MA [MB [-> [HMA [HMAN [HMB HMBN]]]]]].
      pose (ER:=raw_environment _ _ _ _ _ _ _ _ _ E);pose (EN:=normalized_environment _ _ _ _ _ _ ER).
      pose proof (type_normal _ _ _ _ PU) as HA.
      pose proof (type_normal _ _ _ _ PF) as HPT;apply andb_true_iff in HPT as [_ HB].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HU.
      destruct (sorted_replacement r _ _ _ _ PA HA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
      pose (WL:=wf_extend D A' a PA' HA').
      pose (EL:=lifted_environment_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ PA PA' E HA HA' EA).
      pose (ERL:=raw_environment _ _ _ _ _ _ _ _ _ EL);pose (ENL:=normalized_environment _ _ _ _ _ _ ERL).
      destruct (sorted_replacement r _ _ _ _ PB HB _ _ _ WL ENL) as [B' [EB [HB' [PB']]]].
      destruct (sorted_replacement r _ _ _ _ PC HNC _ _ _ WD EN) as [C' [EC' [HC' [PC']]]].
      destruct (hereditary r _ _ _ _ PUN HU _ _ _ WD EN) as [U' [V [EU [EV [[PUN'] Hhead]]]]].
      rewrite EA in EV;injection EV as EV;subst V.
      assert (HPA:covers (canonical PA') MA).
      { exact (composed_result r R k n G D A (𝓤 a) A (𝓤 a) PA PA sigma tau ds mu nu (quote A) A' (𝓤 a) PA' WD MA
          E (proj2 (quote_normal _ _ HA)) EA HMA HMAN). }
      assert (HPB:covers (canonical PB') MB).
      { exact (composed_result r R (S k) (S n) (G&A) (D&A') B (𝓤 b) B (𝓤 b) PB PB
          (transpose sigma) (transpose tau) (lift_scripts ds) (memory_transpose mu) (memory_transpose nu)
          (quote B) B' (𝓤 b) PB' WL MB EL (proj2 (quote_normal _ _ HB)) EB HMB HMBN). }
      assert (HPC:covers (canonical PC') MC).
      { exact (composed_result r R k n G D C (𝓤 b) C (𝓤 b) PC PC sigma tau ds mu nu (quote C) C' (𝓤 b) PC' WD MC
          E (proj2 (quote_normal _ _ HNC)) EC' HMC HMCN). }
      assert (HPUN:covers (canonical PUN') MUN).
      { exact (composed_result r R k n G D U A U A PUN PUN sigma tau ds mu nu (quote U) U' A' PUN' WD MUN
          E (proj2 (quote_normal _ _ HU)) EU HMUN HMUNN). }
      destruct (IHF r R _ _ _ _ _ _ _ WD E HI Mf HMf) as [V [EV [PF' HF']]].
      change (match replace_nf r A tau,replace_nf r B (transpose tau) with Some x,Some y=>Some (Π x y)|_,_=>None end=Some V) in EV.
      rewrite EA,EB in EV;injection EV as EV;subst V.
      destruct (IHU r R _ _ _ _ _ _ _ WD E HI Mu HMu) as [V [EV [PU' HU']]].
      rewrite EA in EV;injection EV as EV;subst V.
      destruct (naturality_exists r r r _ _ B U C dc tau C' B' U' HB HU
        (environment_normal _ _ _ _ EN) EC EC' EB EU) as [e [Ee Ebound]].
      exists C';split;[exact EC'|].
      exists (typ_application D (replace sigma f) (replace sigma u) A' B' C'
        (transported_script r du u sigma ds) U' a b e PF' PU' PUN' PA' PB' PC' HC'
        (transported_readback _ _ _ _ _ _ _ _ _ _ HR (raw_environment_reads _ _ _ _ _ _ ER) EU) Ee).
      cbn [replace];rewrite raw_application;apply cover_keep.
      + apply cover_keep;[apply cover_app;assumption|exact HPUN].
      + apply cover_keep;[exact HPC|apply cover_pi;assumption].
  }
  exact (proj2 H).
Qed.

Theorem actual_output r R k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T)
  sigma tau ds mu nu (WD:wf D) V (Q:typ D (replace sigma t) V) M:
  MemoryEnvironment r R G D sigma tau ds mu nu ->RawCoveredImages G D sigma mu ->
  cleanup (memory_replace mu (lean P)) M ->covers (raw Q) M.
Proof.
  intros E HI HM;destruct (covered_exists _ _ _ _ P r R _ _ _ _ _ _ _ WD E HI M HM) as [V' [EV [Q' HQ]]].
  rewrite (raw_unique _ _ _ _ _ Q Q');exact HQ.
Qed.
End NormalizedRawMemorySubstitution.
Print Assumptions NormalizedRawMemorySubstitution.covered_exists.
Print Assumptions NormalizedRawMemorySubstitution.actual_output.
