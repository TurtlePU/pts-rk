(** Normalizing a raw auxiliary subject introduces no uncovered normal
    witness fields. Bounds are read from the original lean memory's normal
    result, including when a function normalizes to a lambda. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds
  MemoryPruning MemoryFieldCoverage MemoryNormalCoverage MemoryNormalResults
  PositiveNormalizationReadback NormalizationReadbackScripts NormalFormAlgebra
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeReduction
  NormalTypeEnvironments NormalizedHereditarySubstitution NormalizedSourcePackets
  NormalizedRedexAllowance NormalizedAllowanceFields NormalizedMemoryDescent NormalizedTypingMemory
  TypingMemoryCarrier NormalizedLeanMemory NormalizedLeanOperations NormalizedLeanSafety
  NormalizedLeanEnvironments NormalizedLeanCoverage.
Module NormalizedLeanReadback.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryFieldCoverage.MemoryFieldCoverage MemoryNormalCoverage.MemoryNormalCoverage
  MemoryNormalResults.MemoryNormalResults
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalFormAlgebra.NormalFormAlgebra
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction NormalTypeEnvironments.NormalTypeEnvironments
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalizedSourcePackets.NormalizedSourcePackets NormalizedRedexAllowance.NormalizedRedexAllowance
  NormalizedAllowanceFields.NormalizedAllowanceFields NormalizedMemoryDescent.NormalizedMemoryDescent
  NormalizedTypingMemory.NormalizedTypingMemory TypingMemoryCarrier.TypingMemoryCarrier
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanOperations.NormalizedLeanOperations
  NormalizedLeanSafety.NormalizedLeanSafety NormalizedLeanEnvironments.NormalizedLeanEnvironments
  NormalizedLeanCoverage.NormalizedLeanCoverage.

Lemma canonical_result n (G:Ctx nat n) t T (P:typ G t T) h :
  normalb t=true -> memory_normal (memory_rounds h (lean P))=true ->
  canonical P=memory_rounds h (lean P).
Proof.
  intros HT HM;apply (normal_unique _ (lean P));
    [apply pass_reduces|apply canonical_normal,HT|apply memory_rounds_reduces|exact HM].
Qed.
Lemma match_readback n (G:Ctx nat n) t T (P:typ G t T) h d v V (Q:typ G v V)
  u U (Out:typ G u U) :
  normalb u=true -> memory_normal (memory_rounds h (lean P))=true -> readN t d=Some v ->
  covers (canonical Out) (memory_rounds h (lean P)) ->
  covers (canonical Q) (memory_rounds h (lean P)).
Proof.
  intros HU HM EV HC.
  pose proof (MemoryFieldCoverage.MemoryFieldCoverage.erasure _ _ _ HC) as EE.
  rewrite canonical_erasure in EE by exact HU.
  assert (ER:readN (erase (lean P)) d=Some v) by (rewrite lean_erasure;exact EV).
  pose proof (memory_readback _ _ _ _ _ HM ER) as EN;assert (Euv:u=v) by congruence.
  clear EE EN;subst u.
  rewrite (canonical_unique _ _ _ _ _ Q Out);exact HC.
Qed.

Definition ReadbackCoverage {n} (G:Ctx nat n) t T (P:typ G t T) : Prop :=
  forall h d v V (Q:typ G v V),memory_normal (memory_rounds h (lean P))=true ->
  readN t d=Some v -> covers (canonical Q) (memory_rounds h (lean P)).

Lemma lean_normal n (G:Ctx nat n) t T (P:typ G t T) R : allowance P<=R ->
  memory_normal (memory_rounds (S R) (lean P))=true.
Proof.
  intro HP;apply (rounds_normal _ _ _ G),(pruned_safe _ _ _ (lean_pruned _ _ _ _ P)),
    (proj2 allowance_memory _ _ _ _ P _ HP).
Qed.

Theorem readback_coverage : forall n (G:Ctx nat n) t T (P:typ G t T),ReadbackCoverage G t T P.
Proof.
  assert (H:(forall n (G:Ctx nat n),wf G->True) /\
    (forall n (G:Ctx nat n) t T (P:typ G t T),ReadbackCoverage G t T P)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros n G i W IW h d v V Q HM EV.
      assert (𝓤 i=v) by (eapply normal_read_identity;[reflexivity|exact EV]);subst v.
      rewrite (canonical_unique _ _ _ _ _ Q (typ_sort G i W)),
        (canonical_result _ _ _ _ (typ_sort G i W) h eq_refl HM);apply reflexive.
    - intros n G i W IW h d v V Q HM EV.
      assert (var i=v) by (eapply normal_read_identity;[reflexivity|exact EV]);subst v.
      rewrite (canonical_unique _ _ _ _ _ Q (typ_variable G i W)),
        (canonical_result _ _ _ _ (typ_variable G i W) h eq_refl HM);apply reflexive.
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB h d v V Q HM EV.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
      destruct (readback_preserves _ _ _ _ _ _ PAnn HR) as [PA].
      destruct (typed_readback _ _ _ _ PB) as [B' [db [CB [EB [HB' [PB']]]]]].
      pose (Out:=typ_product G A B' A (quote A) a b PA (proj2 (quote_normal _ _ HA)) PB').
      apply (match_readback _ _ _ _ _ h d _ _ Q _ _ Out);[cbn [normalb];rewrite HA,HB';reflexivity|exact HM|exact EV|].
      cbn [lean] in HM;rewrite rounds_keep,rounds_pi,rounds_keep in HM.
      cbn [memory_normal] in HM;repeat rewrite andb_true_iff in HM.
      unfold Out;change (covers (Keep (MPi (canonical PA) (canonical PB'))
        (Keep (MSort (Nat.max (S a) b)) (memory_pass (embed A))))
        (memory_rounds h (Keep (MPi (lean PAnn) (lean PB))
          (Keep (MSort (Nat.max (S a) b)) (embed A))))).
      rewrite rounds_keep,rounds_pi,rounds_keep;apply cover_keep.
      + apply cover_pi;[apply (IHAnn h da _ _ PA);tauto|apply (IHB h db _ _ PB');tauto].
      + apply cover_keep;[rewrite normal_rounds by reflexivity;apply reflexive|].
        assert (HN:memory_normal (embed A)=true) by (rewrite embedded_normal;exact HA).
        rewrite (normal_pass _ _ HN),(normal_rounds _ _ _ HN);apply reflexive.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt h d v V Q HM EV.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
      destruct (typed_readback _ _ _ _ Pt) as [t' [dt [Ct [Et [Ht' [Pt']]]]]].
      pose (Out:=typ_lambda G A t' A B (quote A) a b PA (proj2 (quote_normal _ _ HA)) PA PB HNB Pt').
      apply (match_readback _ _ _ _ _ h d _ _ Q _ _ Out);[cbn [normalb];rewrite HA,Ht';reflexivity|exact HM|exact EV|].
      cbn [lean] in HM;rewrite rounds_keep,rounds_lam,rounds_pi in HM.
      cbn [memory_normal] in HM;repeat rewrite andb_true_iff in HM.
      unfold Out;change (covers (Keep (MLam (canonical PA) (canonical Pt')) (MPi (canonical PA) (canonical PB)))
        (memory_rounds h (Keep (MLam (lean PAnn) (lean Pt)) (MPi (lean PA) (lean PB))))).
      rewrite rounds_keep,rounds_lam,rounds_pi;apply cover_keep.
      + apply cover_lam;[apply (IHAnn h da _ _ PA);tauto|apply (IHt h dt _ _ Pt');tauto].
      + apply cover_pi;rewrite (canonical_result _ _ _ _ _ h) by tauto;apply reflexive.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC h d v V Q HM EV.
      pose proof (type_normal _ _ _ _ PU) as HA.
      pose proof (type_normal _ _ _ _ PF) as HT;apply andb_true_iff in HT as [_ HB].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HU.
      destruct (typed_readback _ _ _ _ PF) as [F [df [CF [EF [HF [PF']]]]]].
      pose proof HM as HM0;cbn [lean] in HM;repeat rewrite rounds_keep in HM;rewrite rounds_pi in HM.
      cbn [memory_normal] in HM;repeat rewrite andb_true_iff in HM.
      assert (HCF:covers (canonical PF') (memory_rounds (S (allowance PF)) (lean PF))).
      { apply (IHF _ df _ _ PF');[apply lean_normal;reflexivity|exact EF]. }
      assert (HCU:covers (canonical PUN) (memory_rounds (S (allowance PU)) (lean PU))).
      { apply (IHU _ du _ _ PUN);[apply lean_normal;reflexivity|exact HR]. }
      assert (HCore:memory_normal (memory_rounds h (MApp (lean PF) (lean PU)))=true) by tauto.
      destruct (isLambda F) eqn:HFL.
      + destruct F;try discriminate HFL;apply andb_true_iff in HF as [HAnn Hbody].
        dependent elimination PF' as [typ_lambda G F1 F2 A B da' a' b' PAnn' ERAnn' PAN' PBN' HBN' Pbody].
        assert (F1=A) by (eapply normal_read_identity;eassumption);subst F1.
        pose (ES:=single_environment a _ G A U a PA HA PUN HU (Nat.le_refl a)).
        pose (mus:=single_memory (canonical PUN)).
        pose (HES:=single_erasure _ _ _ _ PUN HU).
        pose (HSS:=single_safe _ _ _ _ PUN HU).
        pose (HCS:=single_coverage a _ _ A _ PUN HU).
        destruct (hereditary a _ _ _ _ Pbody Hbody _ G _ (context_of_typ PUN) ES)
          as [out [OT [EO [EOT [[PO] Hhead]]]]].
        pose proof (replacement_normal _ _ _ _ _ _ Hbody (environment_normal _ _ _ _ ES) EO) as HO.
        pose proof (coverage a _ _ _ _ Pbody Hbody _ G _ mus (context_of_typ PUN) ES HES HSS HCS _ _ PO EO) as HCB.
        pose (NB:=memory_rounds (S a) (memory_subst (lean Pbody) (canonical PUN))).
        assert (HNN:memory_normal NB=true).
        { exact (replaced_normal a _ _ _ _ _ _ Pbody mus Hbody (context_of_typ PUN)
            (environment_ext _ _ _ _ _ _ _ HES ES) HSS). }
        assert (HRB:memory_reduces _ (memory_subst (canonical Pbody) (canonical PUN)) NB).
        { apply (reaches_normal _ (memory_subst (lean Pbody) (canonical PUN)) NB);
            [apply memory_rounds_reduces|exact HNN|apply reduction_replaced,pass_reduces]. }
        apply (match_readback _ _ _ _ _ h d _ _ Q _ _ PO HO HM0 EV).
        cbn [lean];repeat rewrite rounds_keep;eapply cover_trans.
        * eapply beta_results;[exact HCF|exact HCU|exact HCore| | | |exact HRB|exact HNN|exact HCB].
          -- apply canonical_normal,HA.
          -- change (memory_normal (canonical PAN') && memory_normal (canonical PBN')=true).
             apply andb_true_iff;split;[apply canonical_normal,HA|apply canonical_normal,HBN'].
          -- apply canonical_normal,HU.
        * apply cover_pruned;repeat apply MemoryPruning.MemoryPruning.prune_drop;
            apply MemoryPruning.MemoryPruning.reflexive.
      + pose (Out:=typ_application G F U A B C (quote U) U a b dc PF' PUN PUN PA PB PC
          HNC (proj2 (quote_normal _ _ HU)) EC).
        assert (HN:normalb (app F U)=true) by (cbn [normalb];rewrite HF,HU,HFL;reflexivity).
        apply (match_readback _ _ _ _ _ h d _ _ Q _ _ Out HN HM0 EV).
        unfold Out;change (covers (Keep (Keep (memory_apply (canonical PF') (canonical PUN)) (canonical PUN))
          (Keep (canonical PC) (MPi (canonical PA) (canonical PB))))
          (memory_rounds h (Keep (Keep (MApp (lean PF) (lean PU)) (lean PUN))
            (Keep (lean PC) (MPi (lean PA) (lean PB)))))).
        repeat rewrite rounds_keep;rewrite rounds_pi;apply cover_keep.
        * apply cover_keep.
          -- apply (application_results _ _ _ _ _ _ _ _ _ HCF HCU HCore);[apply apply_reduces|].
             apply normal_neutral_application;[apply canonical_normal,HF|apply canonical_normal,HU|].
             rewrite canonical_erasure by exact HF;exact HFL.
          -- rewrite (canonical_result _ _ _ _ _ h) by tauto;apply reflexive.
        * apply cover_keep;[rewrite (canonical_result _ _ _ _ _ h) by tauto;apply reflexive|].
          apply cover_pi;rewrite (canonical_result _ _ _ _ _ h) by tauto;apply reflexive.
  }
  exact (proj2 H).
Qed.

Corollary bounded_fields n (G:Ctx nat n) t T (P:typ G t T) R M d v V (Q:typ G v V) (W:wf G) B :
  allowance P<=R -> memory_nodes (lean P)<=M -> context_fields W<=B -> readN t d=Some v ->
  typing_fields Q<=Nat.max B (tower (S R) (2*M+2)).
Proof.
  intros HP HSize HW EV.
  assert (HN:memory_normal (memory_rounds (S R) (lean P))=true).
  { apply (rounds_normal _ _ _ G),(pruned_safe _ _ _ (lean_pruned _ _ _ _ P)),
      (proj2 allowance_memory _ _ _ _ P _ HP). }
  pose proof (proj1 (proj1 readback_formed _ _ _ _ EV)) as HV.
  apply (canonical_complete _ _ _ _ Q W _ HV);[lia|].
  eapply Nat.le_trans;[exact (field_bound _ _ _ (readback_coverage _ _ _ _ P _ _ _ _ Q HN EV))|].
  eapply Nat.le_trans;[apply fields_nodes|].
  eapply Nat.le_trans;[apply memory_rounds_nodes|].
  eapply Nat.le_trans with (m:=tower (S R) (2*M+2));[apply tower_monotone;lia|apply Nat.le_max_r].
Qed.

End NormalizedLeanReadback.
Print Assumptions NormalizedLeanReadback.readback_coverage.
Print Assumptions NormalizedLeanReadback.bounded_fields.
