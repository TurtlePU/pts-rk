(** Actual renaming of finite auxiliary typing objects. The supplied target
    context is well formed. A product's normalized-domain classifier is
    extracted from its body's context and is strictly smaller than the body. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import CertificateRenaming
  PositiveNormalizationCertificates PositiveNormalizationReadback
  NormalizationReadbackScripts NormalizedTypeJudgments NormalizedTypeStructure.

Module NormalizedTypeRenaming.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure.

Definition renamed_bounded fuel : forall n (G : Ctx nat n) t T (P : typ G t T),
  typ_size P<fuel -> forall m (D : Ctx nat m) (rho : Fin n -> Fin m),
  wf D -> CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  typ D (rename rho t) (rename rho T).
Proof.
  induction fuel as [|fuel IH]; intros n G t T P HSize m D rho WD HL; [exfalso; lia|].
  destruct P as [n G i W|n G i W|
    n G Ann B A da a b PAnn HR PB|
    n G Ann t A B da a b PAnn HR PA PB HNB Pt|
    n G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR HE];
    cbn [typ_size] in HSize; cbn [rename].
  - exact (typ_sort D i WD).
  - rewrite <- HL; exact (typ_variable D (rho i) WD).
  - pose proof (body_domain_smaller _ _ _ _ _ PB) as HSmall.
    destruct (body_domain _ _ _ _ _ PB) as [aN PNorm] eqn:EN.
    change (typ_size PNorm<typ_size PB) in HSmall.
    assert (PN : typ D (rename rho A) (𝓤 aN)).
    { exact (IH _ _ _ _ PNorm (ltac:(lia)) _ _ _ WD HL). }
    assert (HN : Greedy.normalb (rename rho A)=true).
    { apply normal_rename; exact (proj1 (proj1 readback_formed _ _ _ _ HR)). }
    pose (WN := wf_extend D (rename rho A) aN PN HN).
    eapply typ_product with (A:=rename rho A) (da:=da) (a:=a) (b:=b).
    + exact (IH _ _ _ _ PAnn (ltac:(lia)) _ _ _ WD HL).
    + rewrite (proj1 readback_rename),HR; reflexivity.
    + exact (IH _ _ _ _ PB (ltac:(lia)) _ _ _ WN
        (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)).
  - assert (PN : typ D (rename rho A) (𝓤 a)).
    { exact (IH _ _ _ _ PA (ltac:(lia)) _ _ _ WD HL). }
    assert (HN : Greedy.normalb (rename rho A)=true).
    { apply normal_rename; exact (proj1 (proj1 readback_formed _ _ _ _ HR)). }
    pose (WN := wf_extend D (rename rho A) a PN HN).
    eapply typ_lambda with (da:=da) (a:=a) (b:=b).
    + exact (IH _ _ _ _ PAnn (ltac:(lia)) _ _ _ WD HL).
    + rewrite (proj1 readback_rename),HR; reflexivity.
    + exact PN.
    + exact (IH _ _ _ _ PB (ltac:(lia)) _ _ _ WN
        (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)).
    + apply normal_rename; exact HNB.
    + exact (IH _ _ _ _ Pt (ltac:(lia)) _ _ _ WN
        (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)).
  - assert (PN : typ D (rename rho A) (𝓤 a)).
    { exact (IH _ _ _ _ PA (ltac:(lia)) _ _ _ WD HL). }
    assert (HN : Greedy.normalb (rename rho A)=true).
    { apply normal_rename; exact (type_normal _ _ _ _ Pu). }
    pose (WN := wf_extend D (rename rho A) a PN HN).
    eapply typ_application with (A:=rename rho A) (B:=rename (weak rho) B)
      (du:=du) (U:=rename rho U) (a:=a) (b:=b) (dc:=dc).
    + exact (IH _ _ _ _ Pf (ltac:(lia)) _ _ _ WD HL).
    + exact (IH _ _ _ _ Pu (ltac:(lia)) _ _ _ WD HL).
    + exact (IH _ _ _ _ PUN (ltac:(lia)) _ _ _ WD HL).
    + exact PN.
    + exact (IH _ _ _ _ PB (ltac:(lia)) _ _ _ WN
        (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)).
    + exact (IH _ _ _ _ PC (ltac:(lia)) _ _ _ WD HL).
    + apply normal_rename; exact HNC.
    + rewrite (proj1 readback_rename),HR; reflexivity.
    + rewrite <- rename_subst,(proj1 readback_rename),HE; reflexivity.
Defined.

Definition renamed n (G : Ctx nat n) t T (P : typ G t T)
  m (D : Ctx nat m) (rho : Fin n -> Fin m) (WD : wf D)
  (HL : CertificateRenaming.CertificateRenaming.lookup_renaming G D rho) :
  typ D (rename rho t) (rename rho T) :=
  renamed_bounded (S (typ_size P)) n G t T P (Nat.lt_succ_diag_r _) m D rho WD HL.

Definition weakened n (G : Ctx nat n) t T (P : typ G t T) A a
  (PA : typ G A (𝓤 a)) (HA : Greedy.normalb A=true) : typ (G & A) (shift t) (shift T).
Proof.
  exact (renamed _ _ _ _ P _ (G & A) fsucc (wf_extend G A a PA HA) (fun _=>eq_refl)).
Defined.

End NormalizedTypeRenaming.
Print Assumptions NormalizedTypeRenaming.renamed_bounded.
Print Assumptions NormalizedTypeRenaming.renamed.
Print Assumptions NormalizedTypeRenaming.weakened.
