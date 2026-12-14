(** Original raw subject syntax, not expanded auxiliary proof depth, sets
    the assembly recurrence. The ambient context is a separate input budget. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypingMemory
  NormalizedGradeSupport NormalizedClassifierFields NormalizedNeutralSubstitution
  NormalizedAssemblyBounds NormalizedCodomainAssembly.
Module NormalizedSyntaxAssembly.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedAssemblyBounds.NormalizedAssemblyBounds NormalizedCodomainAssembly.NormalizedCodomainAssembly.

Definition stride R:=4*R+1000.
Theorem context_support :
  (forall n (G:Ctx nat n),wf G->True) /\
  (forall n (G:Ctx nat n) t T (P:typ G t T),forall R,
    typ_supported R P->wf_supported R (context_of_typ P)).
Proof. apply judgment_induction;intros;cbn [typ_supported context_of_typ] in *;intuition. Qed.
Lemma declaration_support n (G:Ctx nat n) A (W:wf (G&A)) R:
  wf_supported R W -> typ_supported R (projT2 (context_declaration _ _ _ W)).
Proof. dependent elimination W;cbn [wf_supported context_declaration declared_type];tauto. Qed.
Lemma domain_support n (G:Ctx nat n) A t T (P:typ (G&A) t T) R:
  typ_supported R P -> typ_supported R (projT2 (body_domain _ _ _ _ _ P)).
Proof. intro H;unfold body_domain;apply declaration_support,(proj2 context_support _ _ _ _ P _ H). Qed.

Lemma extension_memory n (G:Ctx nat n) A a (PA:typ G A (𝓤 a)) HA R h:
  n<=cap R h -> memory_nodes (typing_memory PA)<=cap R h ->
  S n<=cap R (h+16) /\ memory_nodes (context_memory (wf_extend G A a PA HA))<=cap R (h+16).
Proof.
  intros Hn HP;pose proof (cap_linear R h);split;[lia|].
  cbn [context_memory memory_nodes];unfold memory_shift;rewrite memory_rename_nodes;lia.
Qed.

Theorem syntax_memory : forall n (t:Term nat n) (G:Ctx nat n) T (P:typ G t T)
  (W:wf G) R h,typ_supported R P -> n<=cap R h ->
  memory_nodes (context_memory W)<=cap R h ->
  memory_nodes (typing_memory P)<=cap R (h+stride R*nodes t).
Proof.
  intros n t;induction t as [n i|n Ann IHAnn B IHB|n i|n Ann IHAnn t IHt|n f IHf u IHu];
    intros G T P W R h HP Hn HW.
  - dependent elimination P as [typ_sort G i W0].
    match type of G with Ctx nat ?k=>try rename k into n end.
    assert (EW:context_memory W0=context_memory W).
    { exact (proj1 (proj1 NormalizedTypingMemoryUnique.NormalizedTypingMemoryUnique.unique _ _ W0 W)). }
    cbn [typing_memory memory_nodes];rewrite EW.
    eapply Nat.le_trans with (m:=cap R (h+16));[|apply cap_mono;cbn [nodes];unfold stride;lia].
    pose proof (cap_linear R h);lia.
  - dependent elimination P as [typ_product G Ann B A da a b PAnn ER PB].
    match type of G with Ctx nat ?k=>try rename k into n end.
    destruct HP as [Hab [HPAnn HPB]].
    pose proof (IHAnn G _ PAnn W R h HPAnn Hn HW) as HAnn.
    pose (hA:=h+stride R*nodes Ann);fold hA in HAnn.
    assert (HnA:n<=cap R hA) by (eapply Nat.le_trans;[exact Hn|apply cap_mono;unfold hA;lia]).
    pose proof (domain_support _ _ _ _ _ PB R HPB) as HPA.
    destruct (body_domain _ _ _ _ _ PB) as [aN PAN] eqn:EA;cbn [projT2] in HPA.
    pose proof (readback_memory _ _ _ _ PAnn _ _ _ PAN R hA HPAnn HPA ER HnA HAnn) as HAN.
    pose proof (proj1 (proj1 readback_formed _ _ _ _ ER)) as HA.
    pose (WN:=wf_extend G A aN PAN HA).
    pose (hB:=hA+2*R+297+16).
    destruct (extension_memory _ _ _ _ PAN HA R (hA+2*R+297)
      ltac:(eapply Nat.le_trans;[exact HnA|apply cap_mono;lia]) HAN) as [HnB HCtx].
    pose proof (IHB _ _ PB WN R hB HPB HnB HCtx) as HB.
    pose (hC:=hB+stride R*nodes B);fold hC in HB.
    assert (HL:cap R hA<=cap R hC) by (apply cap_mono;unfold hC,hB;lia).
    assert (HN:cap R (hA+2*R+297)<=cap R hC) by (apply cap_mono;unfold hC,hB;lia).
    pose proof (proj1 (typing_root_fields _ _ _ _ PAN)) as HNA.
    change (1+(1+memory_nodes (typing_memory PAnn)+memory_nodes (typing_memory PB))+
      (1+1+memory_nodes (embed A))<=cap R (h+stride R*nodes (Π Ann B))).
    rewrite embed_nodes.
    eapply Nat.le_trans with (m:=cap R (hC+16));[pose proof (cap_linear R hC);lia|].
    apply cap_mono;unfold hC,hB,hA,stride;cbn [nodes];nia.
  - dependent elimination P as [typ_variable G i W0].
    match type of G with Ctx nat ?k=>try rename k into n end.
    assert (EW:context_memory W0=context_memory W).
    { exact (proj1 (proj1 NormalizedTypingMemoryUnique.NormalizedTypingMemoryUnique.unique _ _ W0 W)). }
    pose proof (NormalizedNeutralSubstitution.NormalizedNeutralSubstitution.variable_fields _ _ W0 i) as HF.
    pose proof (NormalizedClassifierFields.NormalizedClassifierFields.type_fields _ _ _ _ (typ_variable G i W0)) as HT.
    pose proof (proj1 fields_retained _ _ W0) as HC;rewrite EW in HC.
    cbn [typing_memory memory_nodes];rewrite EW,embed_nodes.
    eapply Nat.le_trans with (m:=cap R (h+16));[pose proof (cap_linear R h);lia|].
    apply cap_mono;cbn [nodes];unfold stride;lia.
  - dependent elimination P as [typ_lambda G Ann t A B da a b PAnn ER PA PB HNB Pt].
    match type of G with Ctx nat ?k=>try rename k into n end.
    destruct HP as [Hab [HPAnn [HPA [HPB HPt]]]].
    pose proof (IHAnn G _ PAnn W R h HPAnn Hn HW) as HAnn.
    pose (hA:=h+stride R*nodes Ann);fold hA in HAnn.
    assert (HnA:n<=cap R hA) by (eapply Nat.le_trans;[exact Hn|apply cap_mono;unfold hA;lia]).
    pose proof (readback_memory _ _ _ _ PAnn _ _ _ PA R hA HPAnn HPA ER HnA HAnn) as HAN.
    pose proof (proj1 (proj1 readback_formed _ _ _ _ ER)) as HA.
    pose (WN:=wf_extend G A a PA HA).
    pose (hB:=hA+2*R+297+16).
    destruct (extension_memory _ _ _ _ PA HA R (hA+2*R+297)
      ltac:(eapply Nat.le_trans;[exact HnA|apply cap_mono;lia]) HAN) as [HnB HCtx].
    pose proof (IHt _ _ Pt WN R hB HPt HnB HCtx) as Ht.
    pose (hT:=hB+stride R*nodes t);fold hT in Ht.
    assert (HnT:S n<=cap R hT) by (eapply Nat.le_trans;[exact HnB|apply cap_mono;unfold hT;lia]).
    pose proof (classifier_memory _ _ _ _ Pt _ PB R hT HPB HnT Ht) as HB.
    pose (hC:=hT+R+280);fold hC in HB.
    assert (HL:cap R hA<=cap R hC) by (apply cap_mono;unfold hC,hT,hB;lia).
    assert (HN:cap R (hA+2*R+297)<=cap R hC) by (apply cap_mono;unfold hC,hT,hB;lia).
    assert (HT:cap R hT<=cap R hC) by (apply cap_mono;unfold hC;lia).
    change (1+(1+memory_nodes (typing_memory PAnn)+memory_nodes (typing_memory Pt))+
      (1+memory_nodes (typing_memory PA)+memory_nodes (typing_memory PB))<=
      cap R (h+stride R*nodes (lam Ann t))).
    eapply Nat.le_trans with (m:=cap R (hC+16));[pose proof (cap_linear R hC);lia|].
    apply cap_mono;unfold hC,hT,hB,hA,stride;cbn [nodes];nia.
  - dependent elimination P as [typ_application G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC ER EC].
    match type of G with Ctx nat ?k=>try rename k into n end.
    destruct HP as [Hab [HPf [HPu [HPUN [HPA [HPB HPC]]]]]].
    pose proof (IHf _ _ Pf W R h HPf Hn HW) as Hf.
    pose proof (IHu _ _ Pu W R h HPu Hn HW) as Hu.
    pose (h0:=h+stride R*(nodes f+nodes u)).
    assert (HN:n<=cap R h0) by (eapply Nat.le_trans;[exact Hn|apply cap_mono;unfold h0;lia]).
    assert (HF:memory_nodes (typing_memory Pf)<=cap R h0)
      by (eapply Nat.le_trans;[exact Hf|apply cap_mono;unfold h0;nia]).
    assert (HU:memory_nodes (typing_memory Pu)<=cap R h0)
      by (eapply Nat.le_trans;[exact Hu|apply cap_mono;unfold h0;nia]).
    pose proof (type_normal _ _ _ _ Pu) as HA.
    pose (PP:=typ_product G A B A (quote A) a b PA (proj2 (quote_normal _ _ HA)) PB).
    assert (HPP:typ_supported R PP) by (change (Nat.max (S a) b<=R /\ typ_supported R PA /\ typ_supported R PB);auto).
    pose proof (classifier_memory _ _ _ _ Pf _ PP R h0 HPP HN HF) as HPM.
    pose (h1:=h0+R+280);fold h1 in HPM.
    assert (HAM:memory_nodes (typing_memory PA)<=cap R h1).
    { unfold PP in HPM;cbn [typing_memory memory_nodes] in HPM;lia. }
    assert (HBM:memory_nodes (typing_memory PB)<=cap R h1).
    { unfold PP in HPM;cbn [typing_memory memory_nodes] in HPM;lia. }
    pose proof (readback_memory _ _ _ _ Pu _ _ _ PUN R h0 HPu HPUN ER HN HU) as HUN.
    pose proof (type_normal _ _ _ _ Pf) as HNP;apply andb_true_iff in HNP as [_ HNB].
    assert (HC:cap R h0<=cap R h1) by (apply cap_mono;unfold h1;lia).
    pose proof (codomain_memory _ _ _ _ _ _ _ _ _ _ _ PA PB Pu PUN PC R h1
      HNB ER EC ltac:(lia) HPB HPu HPC ltac:(lia) HBM ltac:(lia)) as HM.
    pose (h2:=h1+2*R+297);fold h2 in HM.
    assert (HC1:cap R h1<=cap R h2) by (apply cap_mono;unfold h2;lia).
    assert (HC2:cap R (h0+2*R+297)<=cap R h2) by (apply cap_mono;unfold h2,h1;lia).
    change (1+(1+(1+memory_nodes (typing_memory Pf)+memory_nodes (typing_memory Pu))+
      memory_nodes (typing_memory PUN))+(1+memory_nodes (typing_memory PC)+
      (1+memory_nodes (typing_memory PA)+memory_nodes (typing_memory PB)))<=
      cap R (h+stride R*nodes (app f u))).
    eapply Nat.le_trans with (m:=cap R (h2+16));[pose proof (cap_linear R h2);lia|].
    apply cap_mono;unfold h2,h1,h0,stride;cbn [nodes];nia.
Qed.
End NormalizedSyntaxAssembly.
Print Assumptions NormalizedSyntaxAssembly.syntax_memory.
