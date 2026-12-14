(** Raw auxiliary lean memory renames literally, including reducible subjects. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import CertificateRenaming PositiveNormalizationMemory
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedTypeJudgments
  NormalizedTypeStructure NormalizedTypeRenaming NormalizedTypeClassifier
  NormalizedLeanMemory NormalizedLeanRenaming.
Module NormalizedRawLeanRenaming.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeRenaming.NormalizedTypeRenaming NormalizedTypeClassifier.NormalizedTypeClassifier
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanRenaming.NormalizedLeanRenaming.

Theorem renaming_exists fuel : forall n (G:Ctx nat n) t T (P:typ G t T),
  typ_size P<fuel -> forall m (D:Ctx nat m) (rho:Fin n->Fin m) (WD:wf D),
  CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  exists Q:typ D (rename rho t) (rename rho T),lean Q=memory_rename rho (lean P).
Proof.
  induction fuel as [|fuel IH];intros n G t T P HS m D rho WD HL;[lia|].
  destruct P as [n G i W|n G i W|
    n G Ann B A da a b PAnn HR PB|
    n G Ann t A B da a b PAnn HR PA PB HNB Pt|
    n G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR EC];
    cbn [typ_size] in HS;cbn [rename].
  - exists (typ_sort D i WD);reflexivity.
  - rewrite <-HL;exists (typ_variable D (rho i) WD).
    cbn [lean memory_rename];rewrite HL,embedded_rename;reflexivity.
  - pose proof (body_domain_smaller _ _ _ _ _ PB) as HSize.
    destruct (body_domain _ _ _ _ _ PB) as [aN PN] eqn:EN;
      cbn [projT2] in HSize.
    change (typ_size PN<typ_size PB) in HSize.
    destruct (IH _ _ _ _ PN ltac:(lia) _ _ rho WD HL) as [PN' EPN].
    assert (HN:normalb (rename rho A)=true)
      by (apply normal_rename;exact (proj1 (proj1 readback_formed _ _ _ _ HR))).
    pose (WN:=wf_extend D (rename rho A) aN PN' HN).
    destruct (IH _ _ _ _ PAnn ltac:(lia) _ _ rho WD HL) as [PAnn' EAnn].
    destruct (IH _ _ _ _ PB ltac:(lia) _ _ (weak rho) WN
      (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)) as [PB' EB].
    assert (ER:readN (rename rho Ann) da=Some (rename rho A))
      by (rewrite (proj1 readback_rename),HR;reflexivity).
    exists (typ_product D (rename rho Ann) (rename (weak rho) B) (rename rho A) da a b PAnn' ER PB').
    cbn [rename] in EAnn,EB.
    cbn [lean memory_rename];rewrite EAnn,EB,embedded_rename;reflexivity.
  - destruct (IH _ _ _ _ PA ltac:(lia) _ _ rho WD HL) as [PA' EA].
    assert (HN:normalb (rename rho A)=true)
      by (apply normal_rename;exact (proj1 (proj1 readback_formed _ _ _ _ HR))).
    pose (WN:=wf_extend D (rename rho A) a PA' HN).
    destruct (IH _ _ _ _ PAnn ltac:(lia) _ _ rho WD HL) as [PAnn' EAnn].
    destruct (IH _ _ _ _ PB ltac:(lia) _ _ (weak rho) WN
      (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)) as [PB' EB].
    destruct (IH _ _ _ _ Pt ltac:(lia) _ _ (weak rho) WN
      (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)) as [Pt' Et].
    assert (ER:readN (rename rho Ann) da=Some (rename rho A))
      by (rewrite (proj1 readback_rename),HR;reflexivity).
    exists (typ_lambda D (rename rho Ann) (rename (weak rho) t) (rename rho A)
      (rename (weak rho) B) da a b PAnn' ER PA' PB' (normal_rename _ _ _ _ HNB) Pt').
    cbn [rename] in EAnn,EA,EB,Et.
    cbn [lean memory_rename];rewrite EAnn,EA,EB,Et;reflexivity.
  - destruct (IH _ _ _ _ PA ltac:(lia) _ _ rho WD HL) as [PA' EA].
    assert (HN:normalb (rename rho A)=true) by (apply normal_rename;exact (type_normal _ _ _ _ Pu)).
    pose (WN:=wf_extend D (rename rho A) a PA' HN).
    destruct (IH _ _ _ _ Pf ltac:(lia) _ _ rho WD HL) as [Pf' Ef].
    destruct (IH _ _ _ _ Pu ltac:(lia) _ _ rho WD HL) as [Pu' Eu].
    destruct (IH _ _ _ _ PUN ltac:(lia) _ _ rho WD HL) as [PUN' EUN].
    destruct (IH _ _ _ _ PB ltac:(lia) _ _ (weak rho) WN
      (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)) as [PB' EB].
    destruct (IH _ _ _ _ PC ltac:(lia) _ _ rho WD HL) as [PC' EC'].
    assert (ER:readN (rename rho u) du=Some (rename rho U))
      by (rewrite (proj1 readback_rename),HR;reflexivity).
    assert (ES:readN (subst (rename (weak rho) B) (rename rho U)) dc=Some (rename rho C))
      by (rewrite <-rename_subst,(proj1 readback_rename),EC;reflexivity).
    exists (typ_application D (rename rho f) (rename rho u) (rename rho A)
      (rename (weak rho) B) (rename rho C) du (rename rho U) a b dc
      Pf' Pu' PUN' PA' PB' PC' (normal_rename _ _ _ _ HNC) ER ES).
    cbn [rename] in Ef,Eu,EUN,EA,EB,EC'.
    cbn [lean memory_rename];rewrite Ef,Eu,EUN,EA,EB,EC';reflexivity.
Qed.

Theorem renamed_actual n (G:Ctx nat n) t T (P:typ G t T) m (D:Ctx nat m) rho (WD:wf D) :
  CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  forall Q:typ D (rename rho t) (rename rho T),lean Q=memory_rename rho (lean P).
Proof.
  intros HL Q;destruct (renaming_exists (S (typ_size P)) _ _ _ _ P
    (Nat.lt_succ_diag_r _) _ _ _ WD HL) as [Q' HQ].
  rewrite (lean_unique _ _ _ _ _ Q Q');exact HQ.
Qed.
Corollary weakened_actual n (G:Ctx nat n) t T (P:typ G t T) A a (PA:typ G A (𝓤 a)) HA :
  lean (weakened _ _ _ _ P _ _ PA HA)=memory_shift (lean P).
Proof.
  apply (renamed_actual _ _ _ _ P _ (G&A) fsucc (wf_extend G A a PA HA));intro i;reflexivity.
Qed.
End NormalizedRawLeanRenaming.
Print Assumptions NormalizedRawLeanRenaming.renamed_actual.
Print Assumptions NormalizedRawLeanRenaming.weakened_actual.
