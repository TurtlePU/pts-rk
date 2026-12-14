(** Preservation of auxiliary normal-type data under every ORIGINAL beta
    position, including annotations and arguments. Dependent beta uses raw
    substitution and the stored typing of the normal argument. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalFormAlgebra
  NormalizedTypeJudgments NormalTypeEnvironments RawTypeSubstitution ReadbackTransport.

Module NormalizedTypeReduction.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalFormAlgebra.NormalFormAlgebra
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalTypeEnvironments.NormalTypeEnvironments RawTypeSubstitution.RawTypeSubstitution.

Theorem beta_preserves n (G : Ctx nat n) Ann body u T :
  typ G (app (lam Ann body) u) T -> inhabited (typ G (subst body u) T).
Proof.
  intro P; dependent elimination P as [typ_application G f u A B C du U a b dc
    PF PU PUN PA PB PC HNC HR EC].
  dependent elimination PF as [typ_lambda G Ann body A B da aN bN
    PAnn RAnn PAN PBN HNB Pbody].
  pose proof (type_normal _ _ _ _ PU) as HA.
  destruct (single_raw_typed a _ _ _ _ _ _ _ _ _ PA HA PU PUN HR (Nat.le_refl a) Pbody)
    as [V [EV PV]].
  pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HU.
  pose proof (single_environment a _ _ _ _ _ PA HA PUN HU (Nat.le_refl a)) as EN.
  rewrite subst_nf_replace in EV.
  pose proof (replacement_readback a _ _ _ _ _ HNB (environment_normal _ _ _ _ EN) EV) as RV.
  assert (E : V=C) by (eapply (proj1 script_unique); [exact RV|exact EC]); subst V; exact PV.
Qed.

Theorem step_preserves n t u : Reduction.step nat n t u ->
  forall (G : Ctx nat n) T, typ G t T -> inhabited (typ G u T).
Proof.
  intro S; induction S; intros G R P.
  - dependent elimination P as [typ_product G Ann B A da a b PAnn HR PB].
    destruct (IHS _ _ PAnn) as [PAnn'].
    destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ HR
      (ltac:(apply rtc_in; exact S))) as [d [ER EB]].
    constructor; eapply typ_product; eassumption.
  - dependent elimination P as [typ_product G Ann B A da a b PAnn HR PB].
    destruct (IHS _ _ PB) as [PB'].
    constructor; eapply typ_product; eassumption.
  - dependent elimination P as [typ_lambda G Ann body A B da a b PAnn HR PA PB HNB Pt].
    destruct (IHS _ _ PAnn) as [PAnn'].
    destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ HR
      (ltac:(apply rtc_in; exact S))) as [d [ER EB]].
    constructor; eapply typ_lambda; eassumption.
  - dependent elimination P as [typ_lambda G Ann body A B da a b PAnn HR PA PB HNB Pt].
    destruct (IHS _ _ Pt) as [Pt'].
    constructor; eapply typ_lambda; eassumption.
  - dependent elimination P as [typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC HR EC].
    destruct (IHS _ _ PF) as [PF'].
    constructor; eapply typ_application with (A:=A) (B:=B) (U:=U) (du:=du)
      (a:=a) (b:=b) (dc:=dc); eassumption.
  - dependent elimination P as [typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC HR EC].
    destruct (IHS _ _ PU) as [PU'].
    destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ HR
      (ltac:(apply rtc_in; exact S))) as [d [ER EB]].
    constructor; eapply typ_application with (A:=A) (B:=B) (U:=U) (du:=d)
      (a:=a) (b:=b) (dc:=dc); eassumption.
  - eapply beta_preserves; exact P.
Qed.

Theorem steps_preserve n t u : reduces_to nat n t u ->
  forall (G : Ctx nat n) T, typ G t T -> inhabited (typ G u T).
Proof.
  intro R; induction R; intros G T P; [constructor; exact P|].
  destruct (step_preserves _ _ _ H _ _ P) as [Q]; exact (IHR _ _ Q).
Qed.

Corollary readback_preserves n (G : Ctx nat n) t T v d :
  typ G t T -> readN t d=Some v -> inhabited (typ G v T).
Proof.
  intros P E; apply (steps_preserve _ _ _
    (NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback.readback_reduces _ _ _ _ E));
    exact P.
Qed.

End NormalizedTypeReduction.
Print Assumptions NormalizedTypeReduction.beta_preserves.
Print Assumptions NormalizedTypeReduction.step_preserves.
Print Assumptions NormalizedTypeReduction.steps_preserve.
Print Assumptions NormalizedTypeReduction.readback_preserves.
