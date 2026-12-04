(** Normal auxiliary memory renames literally. Changing or extending the
    ambient context does not copy its proof data into the lean memory. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import CertificateRenaming PositiveNormalizationMemory
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedTypeJudgments
  NormalizedTypeRenaming NormalizedHereditarySubstitution NormalizedLeanMemory.
Module NormalizedLeanRenaming.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeRenaming.NormalizedTypeRenaming
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalizedLeanMemory.NormalizedLeanMemory.

Lemma embedded_rename n (t:Term nat n) : forall m rho,
  memory_rename rho (embed t)=embed (@rename nat n m rho t).
Proof. induction t;intros;cbn [embed memory_rename rename];rewrite ?IHt1,?IHt2;reflexivity. Qed.

Theorem renamed_exists : forall n (G:Ctx nat n) t T (P:typ G t T),
  normalb t=true -> forall m (D:Ctx nat m) rho (WD:wf D),
  CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  exists Q:typ D (rename rho t) (rename rho T),lean Q=memory_rename rho (lean P).
Proof.
  assert (H:(forall n (G:Ctx nat n),wf G->True) /\
    (forall n (G:Ctx nat n) t T (P:typ G t T),
      normalb t=true -> forall m (D:Ctx nat m) rho (WD:wf D),
      CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
      exists Q:typ D (rename rho t) (rename rho T),lean Q=memory_rename rho (lean P))).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros n G i W IW HN m D rho WD HL.
      exists (typ_sort D i WD);reflexivity.
    - intros n G i W IW HN m D rho WD HL.
      cbn [rename];rewrite <-HL;exists (typ_variable D (rho i) WD).
      cbn [lean memory_rename];rewrite HL,embedded_rename;reflexivity.
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB HN m D rho WD HL.
      apply andb_true_iff in HN as [HAnn HB].
      assert (EA:Ann=A) by (eapply normal_read_identity;eassumption);subst A.
      destruct (IHAnn HAnn _ D rho WD HL) as [PA' HA'].
      pose (HN':=normal_rename _ _ rho _ HAnn).
      pose (WN:=wf_extend D (rename rho Ann) a PA' HN').
      pose proof (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ Ann HL) as HLL.
      destruct (IHB HB _ (D&rename rho Ann) (weak rho) WN HLL) as [PB' HB'].
      assert (ER:readN (rename rho Ann) da=Some (rename rho Ann))
        by (rewrite (proj1 readback_rename),HR;reflexivity).
      exists (typ_product D (rename rho Ann) (rename (weak rho) B) (rename rho Ann) da a b PA' ER PB').
      cbn [rename] in HA',HB'.
      cbn [lean memory_rename];rewrite HA',HB',embedded_rename;reflexivity.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt HN m D rho WD HL.
      apply andb_true_iff in HN as [HAnn Ht].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
      destruct (IHA HNA _ D rho WD HL) as [PA' HA'].
      pose (HN':=normal_rename _ _ rho _ HNA).
      pose (WN:=wf_extend D (rename rho A) a PA' HN').
      pose proof (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ A HL) as HLL.
      destruct (IHAnn HAnn _ D rho WD HL) as [PAnn' HAnn'].
      destruct (IHB HNB _ (D&rename rho A) (weak rho) WN HLL) as [PB' HB'].
      destruct (IHt Ht _ (D&rename rho A) (weak rho) WN HLL) as [Pt' Ht'].
      assert (ER:readN (rename rho Ann) da=Some (rename rho A))
        by (rewrite (proj1 readback_rename),HR;reflexivity).
      exists (typ_lambda D (rename rho Ann) (rename (weak rho) t) (rename rho A)
        (rename (weak rho) B) da a b PAnn' ER PA' PB' (normal_rename _ _ _ _ HNB) Pt').
      cbn [rename] in HAnn',HA',HB',Ht'.
      cbn [lean memory_rename];rewrite HAnn',HA',HB',Ht';reflexivity.
    - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR EC HN m D rho WD HL.
      change (normalb f && normalb u && negb (isLambda f)=true) in HN.
      repeat rewrite andb_true_iff in HN;destruct HN as [[Hf Hu] Hlf].
      pose proof (type_normal _ _ _ _ Pu) as HNA.
      pose proof (type_normal _ _ _ _ Pf) as HNAB;apply andb_true_iff in HNAB as [_ HNB].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNU.
      destruct (IHA HNA _ D rho WD HL) as [PA' HA'].
      pose (HN':=normal_rename _ _ rho _ HNA).
      pose (WN:=wf_extend D (rename rho A) a PA' HN').
      pose proof (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ A HL) as HLL.
      destruct (IHB HNB _ (D&rename rho A) (weak rho) WN HLL) as [PB' HB'].
      destruct (IHf Hf _ D rho WD HL) as [Pf' Hf'].
      destruct (IHu Hu _ D rho WD HL) as [Pu' Hu'].
      destruct (IHUN HNU _ D rho WD HL) as [PUN' HUN'].
      destruct (IHC HNC _ D rho WD HL) as [PC' HC'].
      assert (ER:readN (rename rho u) du=Some (rename rho U))
        by (rewrite (proj1 readback_rename),HR;reflexivity).
      assert (ES:readN (subst (rename (weak rho) B) (rename rho U)) dc=Some (rename rho C))
        by (rewrite <-rename_subst,(proj1 readback_rename),EC;reflexivity).
      exists (typ_application D (rename rho f) (rename rho u) (rename rho A)
        (rename (weak rho) B) (rename rho C) du (rename rho U) a b dc
        Pf' Pu' PUN' PA' PB' PC' (normal_rename _ _ _ _ HNC) ER ES).
      cbn [rename] in Hf',Hu',HUN',HA',HB',HC'.
      cbn [lean memory_rename];rewrite Hf',Hu',HUN',HA',HB',HC';reflexivity.
  }
  exact (proj2 H).
Qed.

Theorem renamed_actual n (G:Ctx nat n) t T (P:typ G t T) m (D:Ctx nat m) rho (WD:wf D) :
  normalb t=true -> CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  forall Q:typ D (rename rho t) (rename rho T),lean Q=memory_rename rho (lean P).
Proof.
  intros HN HL Q;destruct (renamed_exists _ _ _ _ P HN _ _ _ WD HL) as [Q' HQ].
  rewrite (lean_unique _ _ _ _ _ Q Q');exact HQ.
Qed.
Corollary weakened_actual n (G:Ctx nat n) t T (P:typ G t T) A a (PA:typ G A (𝓤 a)) HA :
  normalb t=true -> lean (weakened _ _ _ _ P _ _ PA HA)=memory_shift (lean P).
Proof.
  intro HN;apply (renamed_actual _ _ _ _ P _ (G&A) fsucc (wf_extend G A a PA HA) HN).
  intro i;reflexivity.
Qed.
End NormalizedLeanRenaming.
Print Assumptions NormalizedLeanRenaming.renamed_exists.
Print Assumptions NormalizedLeanRenaming.renamed_actual.
Print Assumptions NormalizedLeanRenaming.weakened_actual.
