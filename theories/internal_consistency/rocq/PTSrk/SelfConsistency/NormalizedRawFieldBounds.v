(** Complete fields of raw auxiliary substitution outputs. A common budget
    comes from descendants of the original substituted memory; normal stored
    premises use composed readback/hereditary coverage. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizationScriptWorkers
  NormalFormAlgebra NormalTypeSubstitutionReadback NormalizedTypeJudgments NormalizedTypeStructure
  NormalizedTypeReduction NormalizedHereditarySubstitution NormalTypeEnvironments RawTypeSubstitution
  NormalizedTypingMemory NormalizedClassifierFields NormalizedLeanMemory NormalizedLeanBudgets
  PositiveNormalizationMemoryBounds NormalizedRedexAllowance.
Module NormalizedRawFieldBounds.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalizationScriptWorkers.NormalizationScriptWorkers
  NormalFormAlgebra.NormalFormAlgebra NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalTypeEnvironments.NormalTypeEnvironments RawTypeSubstitution.RawTypeSubstitution
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedClassifierFields.NormalizedClassifierFields
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanBudgets.NormalizedLeanBudgets
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds NormalizedRedexAllowance.NormalizedRedexAllowance.

Definition FieldSpec {k} (G:Ctx nat k) t T (P:typ G t T) : Prop :=
  forall r R n (D:Ctx nat n) sigma tau ds mu nu (WD:wf D) Bound,
  MemoryEnvironment r R G D sigma tau ds mu nu ->
  Bounded (memory_replace mu (lean P)) Bound -> context_fields WD<=Bound -> ImagesBounded D sigma Bound ->
  exists V,replace_nf r T tau=Some V /\
    exists Q:typ D (replace sigma t) V,typing_fields Q<=Bound.

Theorem bounded_exists : forall k (G:Ctx nat k) t T (P:typ G t T),FieldSpec G t T P.
Proof.
  assert (H:(forall k (G:Ctx nat k),wf G->True) /\
    (forall k (G:Ctx nat k) t T (P:typ G t T),FieldSpec G t T P)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros k G i W IW r R n D sigma tau ds mu nu WD Bound E HM HW HI.
      pose proof (replaced_root _ _ _ _ _ (typ_sort G i W) mu sigma Bound (raw_erasure _ _ _ _ _ _ _ _ _ E) HM) as HRoot.
      exists (𝓤 0);split;[reflexivity|];exists (typ_sort D i WD).
      cbn [typing_fields nodes replace] in *;lia.
    - intros k G i W IW r R n D sigma tau ds mu nu WD Bound E HM HW HI.
      destruct (raw_environment_typed _ _ _ _ _ _ (raw_environment _ _ _ _ _ _ _ _ _ E) i) as [V [EV [Q]]].
      exists V;split;[exact EV|];exists Q;apply HI.
    - intros k G Ann B A da a b PAnn IHAnn HR PB IHB r R n D sigma tau ds mu nu WD Bound E HM HW HI.
      pose (P:=typ_product G Ann B A da a b PAnn HR PB).
      pose proof (replaced_root _ _ _ _ _ P mu sigma Bound (raw_erasure _ _ _ _ _ _ _ _ _ E) HM) as HRoot.
      pose proof (replaced_type_bound _ _ _ _ _ _ _ _ P _ _ _ _ _ WD Bound _ E HM eq_refl) as HType.
      cbn [lean memory_replace] in HM;destruct (bounded_keep _ _ _ _ HM) as [HMCore HMT].
      destruct (bounded_pi _ _ _ _ HMCore) as [HMAnn HMB].
      pose (ER:=raw_environment _ _ _ _ _ _ _ _ _ E).
      pose (EN:=normalized_environment _ _ _ _ _ _ ER).
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
      destruct (readback_preserves _ _ _ _ _ _ PAnn HR) as [PN].
      destruct (sorted_replacement r _ _ _ _ PN HA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
      assert (HPA:typing_fields PA'<=Bound).
      { exact (normal_fields r R k n G D Ann (𝓤 a) A (𝓤 a) PAnn PN sigma tau ds mu nu da A' (𝓤 a) PA' WD Bound
          E HR HMAnn HW EA). }
      pose (WL:=wf_extend D A' a PA' HA').
      pose (EL:=lifted_environment_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ PN PA' E HA HA' EA).
      pose (HIL:=lifted_field_images _ _ _ _ _ _ _ _ _ _ PA' HA' Bound ER HI HPA).
      destruct (IHAnn r R _ _ _ _ _ _ _ WD Bound E HMAnn HW HI) as [V [EV [PAnn' HAnn']]].
      change (Some (𝓤 a)=Some V) in EV;injection EV as EV;subst V.
      destruct (IHB r R _ _ _ _ _ _ _ WL Bound EL HMB HPA HIL) as [V [EV [PB' HB']]].
      change (Some (𝓤 b)=Some V) in EV;injection EV as EV;subst V.
      exists (𝓤 (Nat.max (S a) b));split;[reflexivity|].
      exists (typ_product D (replace sigma Ann) (replace (transpose sigma) B) A'
        (transported_script r da Ann sigma ds) a b PAnn'
        (transported_readback _ _ _ _ _ _ _ _ _ _ HR (raw_environment_reads _ _ _ _ _ _ ER) EA) PB').
      pose proof (subject_fields _ _ _ _ PA');cbn [typing_fields];repeat apply Nat.max_lub;try assumption;lia.
    - intros k G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt r R n D sigma tau ds mu nu WD Bound E HM HW HI.
      pose (P:=typ_lambda G Ann t A B da a b PAnn HR PA PB HNB Pt).
      pose proof (replaced_root _ _ _ _ _ P mu sigma Bound (raw_erasure _ _ _ _ _ _ _ _ _ E) HM) as HRoot.
      pose proof HM as HM0;cbn [lean memory_replace] in HM.
      destruct (bounded_keep _ _ _ _ HM) as [HMCore HMT].
      destruct (bounded_lam _ _ _ _ HMCore) as [HMAnn HMt].
      destruct (bounded_pi _ _ _ _ HMT) as [HMA HMB].
      pose (ER:=raw_environment _ _ _ _ _ _ _ _ _ E);pose (EN:=normalized_environment _ _ _ _ _ _ ER).
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
      destruct (sorted_replacement r _ _ _ _ PA HA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
      assert (HPA:typing_fields PA'<=Bound).
      { exact (normal_fields r R k n G D A (𝓤 a) A (𝓤 a) PA PA sigma tau ds mu nu (quote A) A' (𝓤 a) PA' WD Bound
          E (proj2 (quote_normal _ _ HA)) HMA HW EA). }
      pose (WL:=wf_extend D A' a PA' HA').
      pose (EL:=lifted_environment_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ PA PA' E HA HA' EA).
      pose (ERL:=raw_environment _ _ _ _ _ _ _ _ _ EL);pose (ENL:=normalized_environment _ _ _ _ _ _ ERL).
      pose (HIL:=lifted_field_images _ _ _ _ _ _ _ _ _ _ PA' HA' Bound ER HI HPA).
      destruct (sorted_replacement r _ _ _ _ PB HNB _ _ _ WL ENL) as [B' [EB [HB' [PB']]]].
      assert (HPB:typing_fields PB'<=Bound).
      { exact (normal_fields r R (S k) (S n) (G&A) (D&A') B (𝓤 b) B (𝓤 b) PB PB
          (transpose sigma) (transpose tau) (lift_scripts ds) (memory_transpose mu) (memory_transpose nu)
          (quote B) B' (𝓤 b) PB' WL Bound EL (proj2 (quote_normal _ _ HNB)) HMB HPA EB). }
      destruct (IHAnn r R _ _ _ _ _ _ _ WD Bound E HMAnn HW HI) as [V [EV [PAnn' HAnn']]].
      change (Some (𝓤 a)=Some V) in EV;injection EV as EV;subst V.
      destruct (IHt r R _ _ _ _ _ _ _ WL Bound EL HMt HPA HIL) as [V [EV [Pt' Ht']]].
      rewrite EB in EV;injection EV as EV;subst V.
      assert (ET:replace_nf r (Π A B) tau=Some (Π A' B')) by
        (change (match replace_nf r A tau,replace_nf r B (transpose tau) with Some x,Some y=>Some (Π x y)|_,_=>None end=Some (Π A' B'));now rewrite EA,EB).
      pose proof (replaced_type_bound _ _ _ _ _ _ _ _ P _ _ _ _ _ WD Bound _ E HM0 ET) as HType.
      exists (Π A' B');split;[exact ET|].
      exists (typ_lambda D (replace sigma Ann) (replace (transpose sigma) t) A' B'
        (transported_script r da Ann sigma ds) a b PAnn'
        (transported_readback _ _ _ _ _ _ _ _ _ _ HR (raw_environment_reads _ _ _ _ _ _ ER) EA) PA' PB' HB' Pt').
      cbn [typing_fields];repeat apply Nat.max_lub;assumption.
    - intros k G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC
        r R n D sigma tau ds mu nu WD Bound E HM HW HI.
      pose (P:=typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC HR EC).
      pose proof (replaced_root _ _ _ _ _ P mu sigma Bound (raw_erasure _ _ _ _ _ _ _ _ _ E) HM) as HRoot.
      pose proof HM as HM0;cbn [lean memory_replace] in HM.
      destruct (bounded_keep _ _ _ _ HM) as [HMCore HMT].
      destruct (bounded_keep _ _ _ _ HMCore) as [HMApp HMUN].
      destruct (bounded_app _ _ _ _ HMApp) as [HMF HMU].
      destruct (bounded_keep _ _ _ _ HMT) as [HMC HMP].
      destruct (bounded_pi _ _ _ _ HMP) as [HMA HMB].
      pose (ER:=raw_environment _ _ _ _ _ _ _ _ _ E);pose (EN:=normalized_environment _ _ _ _ _ _ ER).
      pose proof (type_normal _ _ _ _ PU) as HA.
      pose proof (type_normal _ _ _ _ PF) as HPT;apply andb_true_iff in HPT as [_ HB].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HU.
      destruct (sorted_replacement r _ _ _ _ PA HA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
      assert (HPA:typing_fields PA'<=Bound).
      { exact (normal_fields r R k n G D A (𝓤 a) A (𝓤 a) PA PA sigma tau ds mu nu (quote A) A' (𝓤 a) PA' WD Bound
          E (proj2 (quote_normal _ _ HA)) HMA HW EA). }
      pose (WL:=wf_extend D A' a PA' HA').
      pose (EL:=lifted_environment_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ PA PA' E HA HA' EA).
      pose (ERL:=raw_environment _ _ _ _ _ _ _ _ _ EL);pose (ENL:=normalized_environment _ _ _ _ _ _ ERL).
      destruct (sorted_replacement r _ _ _ _ PB HB _ _ _ WL ENL) as [B' [EB [HB' [PB']]]].
      assert (HPB:typing_fields PB'<=Bound).
      { exact (normal_fields r R (S k) (S n) (G&A) (D&A') B (𝓤 b) B (𝓤 b) PB PB
          (transpose sigma) (transpose tau) (lift_scripts ds) (memory_transpose mu) (memory_transpose nu)
          (quote B) B' (𝓤 b) PB' WL Bound EL (proj2 (quote_normal _ _ HB)) HMB HPA EB). }
      destruct (sorted_replacement r _ _ _ _ PC HNC _ _ _ WD EN) as [C' [EC' [HC' [PC']]]].
      assert (HPC:typing_fields PC'<=Bound).
      { exact (normal_fields r R k n G D C (𝓤 b) C (𝓤 b) PC PC sigma tau ds mu nu (quote C) C' (𝓤 b) PC' WD Bound
          E (proj2 (quote_normal _ _ HNC)) HMC HW EC'). }
      destruct (hereditary r _ _ _ _ PUN HU _ _ _ WD EN) as [U' [V [EU [EV [[PUN'] Hhead]]]]].
      rewrite EA in EV;injection EV as EV;subst V.
      assert (HPUN:typing_fields PUN'<=Bound).
      { exact (normal_fields r R k n G D U A U A PUN PUN sigma tau ds mu nu (quote U) U' A' PUN' WD Bound
          E (proj2 (quote_normal _ _ HU)) HMUN HW EU). }
      destruct (IHF r R _ _ _ _ _ _ _ WD Bound E HMF HW HI) as [V [EV [PF' HF']]].
      change (match replace_nf r A tau,replace_nf r B (transpose tau) with Some x,Some y=>Some (Π x y)|_,_=>None end=Some V) in EV.
      rewrite EA,EB in EV;injection EV as EV;subst V.
      destruct (IHU r R _ _ _ _ _ _ _ WD Bound E HMU HW HI) as [V [EV [PU' HU']]].
      rewrite EA in EV;injection EV as EV;subst V.
      destruct (naturality_exists r r r _ _ B U C dc tau C' B' U' HB HU
        (environment_normal _ _ _ _ EN) EC EC' EB EU) as [e [Ee Ebound]].
      pose proof (replaced_type_bound _ _ _ _ _ _ _ _ P _ _ _ _ _ WD Bound _ E HM0 EC') as HType.
      exists C';split;[exact EC'|].
      exists (typ_application D (replace sigma f) (replace sigma u) A' B' C'
        (transported_script r du u sigma ds) U' a b e PF' PU' PUN' PA' PB' PC' HC'
        (transported_readback _ _ _ _ _ _ _ _ _ _ HR (raw_environment_reads _ _ _ _ _ _ ER) EU) Ee).
      cbn [typing_fields];repeat apply Nat.max_lub;assumption.
  }
  exact (proj2 H).
Qed.

Theorem actual_output r R k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T)
  sigma tau ds mu nu (WD:wf D) B V (Q:typ D (replace sigma t) V) :
  MemoryEnvironment r R G D sigma tau ds mu nu -> Bounded (memory_replace mu (lean P)) B ->
  context_fields WD<=B -> ImagesBounded D sigma B -> typing_fields Q<=B.
Proof.
  intros E HB HW HI;destruct (bounded_exists _ _ _ _ P r R _ _ _ _ _ _ _ WD B E HB HW HI) as [V' [EV [Q' HQ]]].
  rewrite (actual_fields _ _ _ _ _ Q' Q);exact HQ.
Qed.

Theorem bounded_output r R k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T)
  sigma tau ds mu nu (WD:wf D) C I M K V (Q:typ D (replace sigma t) V) :
  MemoryEnvironment r R G D sigma tau ds mu nu -> context_fields WD<=C -> ImagesBounded D sigma I ->
  memory_nodes (lean P)<=M -> 1<=K -> (forall i,memory_nodes (mu i)<=K) ->
  typing_fields Q<=Nat.max C (Nat.max I
    (tower (S (Nat.max (Nat.max R (allowance P)) r)) (2*(M*K)+2))).
Proof.
  intros E HC HI HM HK HImages.
  set (h:=S (Nat.max (Nat.max R (allowance P)) r)).
  set (B:=Nat.max C (Nat.max I (tower h (2*(M*K)+2)))).
  apply (actual_output _ _ _ _ _ _ _ _ P _ _ _ _ _ WD B _ Q E).
  - apply (bounded_normal _ _ (memory_rounds h (memory_replace mu (lean P))));
      [apply memory_rounds_reduces|exact (raw_input_normal _ _ _ _ _ _ _ _ P _ _ _ _ _ WD E)|].
    eapply Nat.le_trans;[apply memory_rounds_nodes|].
    eapply Nat.le_trans with (m:=tower h (2*(M*K)+2)).
    + apply tower_monotone;pose proof (memory_replace_nodes _ (lean P) _ mu K HK HImages);nia.
    + unfold B;lia.
  - unfold B;lia.
  - intros i T' Q';pose proof (HI i T' Q');unfold B;lia.
Qed.

End NormalizedRawFieldBounds.
Print Assumptions NormalizedRawFieldBounds.bounded_exists.
Print Assumptions NormalizedRawFieldBounds.actual_output.
Print Assumptions NormalizedRawFieldBounds.bounded_output.
