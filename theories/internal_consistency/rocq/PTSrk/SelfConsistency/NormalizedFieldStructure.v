(** Structural auxiliary-field bounds. Context extraction, arbitrary
    renaming and actual lookup/classifier extraction preserve a common field
    maximum. Derivation-independent fields transfer the constructed bound to
    every witness at the same judgment. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Greedy.
From PTSrk.SelfConsistency Require Import CertificateRenaming
  PositiveNormalizationCertificates PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeRenaming
  NormalizedTypeClassifier NormalizedTypingMemory NormalizedTypingMemoryUnique.
Module NormalizedFieldStructure.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeRenaming.NormalizedTypeRenaming NormalizedTypeClassifier.NormalizedTypeClassifier
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedTypingMemoryUnique.NormalizedTypingMemoryUnique.

Theorem extracted_context :
  (forall n (G:Ctx nat n) (W:wf G),True) /\
  (forall n (G:Ctx nat n) t T (P:typ G t T),context_fields (context_of_typ P)<=typing_fields P).
Proof. apply judgment_induction;intros;cbn [context_of_typ typing_fields];try exact I;lia. Qed.
Lemma context_bound n (G:Ctx nat n) t T (P:typ G t T) (W:wf G) : context_fields W<=typing_fields P.
Proof.
  pose proof (proj1 (proj2 (proj1 unique _ _ W (context_of_typ P)))) as E;
    rewrite E;apply (proj2 extracted_context).
Qed.
Lemma declaration_fields n (G:Ctx nat n) A (W:wf (G&A)) :
  typing_fields (projT2 (context_declaration n G A W))=context_fields W.
Proof. dependent elimination W;reflexivity. Qed.
Lemma domain_fields n (G:Ctx nat n) A t T (P:typ (G&A) t T) :
  typing_fields (projT2 (body_domain n G A t T P))<=typing_fields P.
Proof. unfold body_domain;rewrite declaration_fields;apply (proj2 extracted_context). Qed.

Theorem renaming_exists fuel : forall n (G:Ctx nat n) t T (P:typ G t T),
  typ_size P<fuel -> forall m (D:Ctx nat m) (rho:Fin n->Fin m) (WD:wf D) K,
  CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  typing_fields P<=K -> context_fields WD<=K ->
  exists Q:typ D (rename rho t) (rename rho T),typing_fields Q<=K.
Proof.
  induction fuel as [|fuel IH];intros n G t T P HS m D rho WD K HL HF HW;[lia|].
  destruct P as [n G i W|n G i W|
    n G Ann B A da a b PAnn HR PB|
    n G Ann t A B da a b PAnn HR PA PB HNB Pt|
    n G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR EC];
    cbn [typ_size] in HS;cbn [typing_fields] in HF;cbn [rename].
  - exists (typ_sort D i WD);cbn [typing_fields nodes] in *;lia.
  - rewrite <-HL;exists (typ_variable D (rho i) WD).
    cbn [typing_fields];rewrite HL,nodes_rename;cbn [nodes] in *;lia.
  - pose proof (body_domain_smaller _ _ _ _ _ PB) as HSize;
      pose proof (domain_fields _ _ _ _ _ PB) as HFields.
    destruct (body_domain _ _ _ _ _ PB) as [aN PN] eqn:EN;
      cbn [projT2] in HSize,HFields.
    change (typ_size PN<typ_size PB) in HSize.
    change (typing_fields PN<=typing_fields PB) in HFields.
    destruct (IH _ _ _ _ PN ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PN' HPN].
    assert (HN:normalb (rename rho A)=true)
      by (apply normal_rename;exact (proj1 (proj1 readback_formed _ _ _ _ HR))).
    pose (WN:=wf_extend D (rename rho A) aN PN' HN).
    assert (HWN:context_fields WN<=K) by exact HPN.
    destruct (IH _ _ _ _ PAnn ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PAnn' HAnn].
    destruct (IH _ _ _ _ PB ltac:(lia) _ _ (weak rho) WN K
      (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)
      ltac:(lia) HWN) as [PB' HB].
    assert (ER:readN (rename rho Ann) da=Some (rename rho A))
      by (rewrite (proj1 readback_rename),HR;reflexivity).
    exists (typ_product D (rename rho Ann) (rename (weak rho) B) (rename rho A) da a b PAnn' ER PB').
    cbn [typing_fields nodes] in *;rewrite !nodes_rename;repeat apply Nat.max_lub;try assumption;lia.
  - destruct (IH _ _ _ _ PA ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PA' HA].
    assert (HN:normalb (rename rho A)=true)
      by (apply normal_rename;exact (proj1 (proj1 readback_formed _ _ _ _ HR))).
    pose (WN:=wf_extend D (rename rho A) a PA' HN).
    assert (HWN:context_fields WN<=K) by exact HA.
    destruct (IH _ _ _ _ PAnn ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PAnn' HAnn].
    destruct (IH _ _ _ _ PB ltac:(lia) _ _ (weak rho) WN K
      (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)
      ltac:(lia) HWN) as [PB' HB].
    destruct (IH _ _ _ _ Pt ltac:(lia) _ _ (weak rho) WN K
      (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)
      ltac:(lia) HWN) as [Pt' Ht].
    assert (ER:readN (rename rho Ann) da=Some (rename rho A))
      by (rewrite (proj1 readback_rename),HR;reflexivity).
    exists (typ_lambda D (rename rho Ann) (rename (weak rho) t) (rename rho A)
      (rename (weak rho) B) da a b PAnn' ER PA' PB' (normal_rename _ _ _ _ HNB) Pt').
    cbn [typing_fields nodes] in *;rewrite !nodes_rename;repeat apply Nat.max_lub;try assumption;lia.
  - destruct (IH _ _ _ _ PA ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PA' HA].
    assert (HN:normalb (rename rho A)=true) by (apply normal_rename;exact (type_normal _ _ _ _ Pu)).
    pose (WN:=wf_extend D (rename rho A) a PA' HN).
    assert (HWN:context_fields WN<=K) by exact HA.
    destruct (IH _ _ _ _ Pf ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [Pf' Hf].
    destruct (IH _ _ _ _ Pu ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [Pu' Hu].
    destruct (IH _ _ _ _ PUN ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PUN' HUN].
    destruct (IH _ _ _ _ PB ltac:(lia) _ _ (weak rho) WN K
      (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)
      ltac:(lia) HWN) as [PB' HB].
    destruct (IH _ _ _ _ PC ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PC' HC].
    assert (ER:readN (rename rho u) du=Some (rename rho U))
      by (rewrite (proj1 readback_rename),HR;reflexivity).
    assert (ES:readN (subst (rename (weak rho) B) (rename rho U)) dc=Some (rename rho C))
      by (rewrite <-rename_subst,(proj1 readback_rename),EC;reflexivity).
    exists (typ_application D (rename rho f) (rename rho u) (rename rho A)
      (rename (weak rho) B) (rename rho C) du (rename rho U) a b dc
      Pf' Pu' PUN' PA' PB' PC' (normal_rename _ _ _ _ HNC) ER ES).
    cbn [typing_fields nodes] in *;rewrite !nodes_rename;repeat apply Nat.max_lub;try assumption;lia.
Qed.

Theorem renamed_fields n (G:Ctx nat n) t T (P:typ G t T) m (D:Ctx nat m) rho (WD:wf D) K :
  CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  typing_fields P<=K -> context_fields WD<=K ->
  forall Q:typ D (rename rho t) (rename rho T),typing_fields Q<=K.
Proof.
  intros HL HP HW Q;destruct (renaming_exists (S (typ_size P)) _ _ _ _ P
    (Nat.lt_succ_diag_r _) _ _ _ WD K HL HP HW) as [Q' HQ].
  rewrite (typing_fields_unique _ _ _ _ Q Q');exact HQ.
Qed.
Corollary weakened_fields n (G:Ctx nat n) t T (P:typ G t T) A a (PA:typ G A (𝓤 a)) HA K :
  typing_fields P<=K -> typing_fields PA<=K -> typing_fields (weakened _ _ _ _ P _ _ PA HA)<=K.
Proof.
  intros HP HA';apply (renamed_fields _ _ _ _ P _ (G&A) fsucc (wf_extend G A a PA HA) K);
    [intro i;reflexivity|exact HP|exact HA'].
Qed.
End NormalizedFieldStructure.
Print Assumptions NormalizedFieldStructure.context_bound.
Print Assumptions NormalizedFieldStructure.domain_fields.
Print Assumptions NormalizedFieldStructure.renaming_exists.
Print Assumptions NormalizedFieldStructure.renamed_fields.
Print Assumptions NormalizedFieldStructure.weakened_fields.
