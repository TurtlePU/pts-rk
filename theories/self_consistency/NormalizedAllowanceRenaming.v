(** Renaming and binder lifting preserve the independent redex allowance.
    The statement applies to every auxiliary derivation of the renamed term. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts CertificateRenaming
  NormalizedTypeJudgments NormalizedTypeViews NormalizedTypeStructure NormalizedTypeRenaming
  NormalizedOperationalRanks NormalizedRedexAllowance.

Module NormalizedAllowanceRenaming.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeViews.NormalizedTypeViews
  NormalizedTypeStructure.NormalizedTypeStructure NormalizedTypeRenaming.NormalizedTypeRenaming
  NormalizedOperationalRanks.NormalizedOperationalRanks
  NormalizedRedexAllowance.NormalizedRedexAllowance.

Lemma rank_renaming n m (G : Ctx nat n) (D : Ctx nat m) rho t r :
  wf D -> CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  TypeRank G t r -> TypeRank D (rename rho t) r.
Proof.
  intros WD HL [T [[PT] [PC]]];exists (rename rho T);split;constructor.
  - exact (renamed _ _ _ _ PT _ _ _ WD HL).
  - exact (renamed _ _ _ _ PC _ _ _ WD HL).
Qed.

Lemma lambda_rename n m (t : Term nat n) (rho : Fin n -> Fin m) :
  isLambda (rename rho t)=isLambda t.
Proof. destruct t;reflexivity. Qed.

Theorem allowance_renaming : forall n (G : Ctx nat n) t T (P : typ G t T),
  forall m (D : Ctx nat m) rho,
  wf D -> CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  forall V (Q : typ D (rename rho t) V),allowance Q=allowance P.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G->True) /\
    (forall n (G : Ctx nat n) t T (P : typ G t T),
      forall m (D : Ctx nat m) rho,
      wf D -> CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
      forall V (Q : typ D (rename rho t) V),allowance Q=allowance P)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros n G i W IW m D rho WD HL V Q;dependent elimination Q;reflexivity.
    - intros n G i W IW m D rho WD HL V Q;dependent elimination Q;reflexivity.
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB m D rho WD HL V Q.
      dependent elimination Q as [typ_product D Ann' B' A2 da2 a2 b2 PAnn2 HR2 PB2].
      assert (ER : readN (rename rho Ann) da=Some (rename rho A)).
      { rewrite (proj1 readback_rename),HR;reflexivity. }
      assert (EA : rename rho A=A2) by (eapply (proj1 script_unique);[exact ER|exact HR2]).
      subst A2;cbn [allowance].
      rewrite (IHAnn _ _ _ WD HL _ PAnn2).
      rewrite (IHB _ _ _ (context_of_typ PB2)
        (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL) _ PB2).
      reflexivity.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT m D rho WD HL V Q.
      dependent elimination Q as [typ_lambda D Ann' t' A2 B2 da2 a2 b2 PAnn2 HR2 PA2 PB2 HNB2 PT2].
      assert (ER : readN (rename rho Ann) da=Some (rename rho A)).
      { rewrite (proj1 readback_rename),HR;reflexivity. }
      assert (EA : rename rho A=A2) by (eapply (proj1 script_unique);[exact ER|exact HR2]).
      subst A2;cbn [allowance].
      rewrite (IHAnn _ _ _ WD HL _ PAnn2).
      rewrite (IHT _ _ _ (context_of_typ PT2)
        (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL) _ PT2).
      reflexivity.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR HE m D rho WD HL V Q.
      dependent elimination Q as [typ_application D f' u' A2 B2 C2 du2 U2 a2 b2 dc2 PF2 PU2 PUN2 PA2 PB2 PC2 HNC2 HR2 HE2].
      pose proof (function_rank _ _ _ _ _ _ _ PF PA PB) as HF.
      pose proof (rank_renaming _ _ _ _ _ _ _ WD HL HF) as HF'.
      pose proof (function_rank _ _ _ _ _ _ _ PF2 PA2 PB2) as HF2.
      pose proof (rank_unique _ _ _ _ _ HF' HF2) as E.
      cbn [allowance];rewrite (IHF _ _ _ WD HL _ PF2),(IHU _ _ _ WD HL _ PU2),lambda_rename,E.
      reflexivity.
  }
  exact (proj2 H).
Qed.

Corollary allowance_weakened n (G : Ctx nat n) t T (P : typ G t T) A a
  (PA : typ G A (𝓤 a)) (HA : normalb A=true) V (Q : typ (G & A) (shift t) V) :
  allowance Q=allowance P.
Proof.
  exact (allowance_renaming _ _ _ _ P _ _ fsucc (wf_extend G A a PA HA) (fun _=>eq_refl) _ Q).
Qed.

End NormalizedAllowanceRenaming.
Print Assumptions NormalizedAllowanceRenaming.rank_renaming.
Print Assumptions NormalizedAllowanceRenaming.allowance_renaming.
Print Assumptions NormalizedAllowanceRenaming.allowance_weakened.
