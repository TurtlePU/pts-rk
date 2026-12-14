(** Arbitrary original reductions preserve the independent source allowance. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedTypeJudgments
  NormalizedTypeReduction ReadbackTransport NormalizedOperationalRanks
  NormalizedRedexAllowance NormalizedGreedyDescent.
Module NormalizedAllowanceReduction.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeReduction.NormalizedTypeReduction
  NormalizedOperationalRanks.NormalizedOperationalRanks NormalizedRedexAllowance.NormalizedRedexAllowance
  NormalizedGreedyDescent.NormalizedGreedyDescent.

Lemma step_exposes n t u : step nat n t u -> forall (G : Ctx nat n) T (P : typ G t T) r,
  TypeRank G t r -> isLambda t=false -> isLambda u=true -> r<=allowance P.
Proof.
  intro E;destruct E;intros G X P r HR HB HA;try discriminate.
  dependent elimination P as [typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC Hread HE].
  assert (HT : TypeRank G (app (lam T f) u) b).
  { exists C;split;constructor;[eapply typ_application;eassumption|exact PC]. }
  pose proof (rank_unique _ _ _ _ _ HR HT);cbn [allowance isLambda];pose proof (Nat.le_max_r (S a) b);lia.
Qed.

Theorem allowance_step n t u : step nat n t u ->
  forall (G : Ctx nat n) T (P : typ G t T) R,allowance P<=R ->
  forall V (Q : typ G u V),allowance Q<=R.
Proof.
  intro E;induction E;intros G X P R HP V Q.
  - dependent elimination P as [typ_product G Ann B A da a b PA HR PB].
    dependent elimination Q as [typ_product G Ann' B A2 da2 a2 b2 PA2 HR2 PB2].
    destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ HR (ltac:(apply rtc_in;exact E))) as [d [ER EB]].
    assert (EA : A=A2) by (eapply (proj1 script_unique);[exact ER|exact HR2]);subst A2.
    cbn [allowance] in HP|-*;pose proof (IHE _ _ PA R (ltac:(lia)) _ PA2).
    pose proof (allowance_unique _ _ _ _ PB _ PB2);lia.
  - dependent elimination P as [typ_product G Ann B A da a b PA HR PB].
    dependent elimination Q as [typ_product G Ann B' A2 da2 a2 b2 PA2 HR2 PB2].
    assert (EA : A=A2) by (eapply (proj1 script_unique);[exact HR|exact HR2]);subst A2.
    cbn [allowance] in HP|-*;pose proof (IHE _ _ PB R (ltac:(lia)) _ PB2).
    pose proof (allowance_unique _ _ _ _ PA _ PA2);lia.
  - dependent elimination P as [typ_lambda G Ann body A B da a b PA HR PAN PB HNB Pt].
    dependent elimination Q as [typ_lambda G Ann' body A2 B2 da2 a2 b2 PA2 HR2 PAN2 PB2 HNB2 Pt2].
    destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ HR (ltac:(apply rtc_in;exact E))) as [d [ER EB]].
    assert (EA : A=A2) by (eapply (proj1 script_unique);[exact ER|exact HR2]);subst A2.
    cbn [allowance] in HP|-*;pose proof (IHE _ _ PA R (ltac:(lia)) _ PA2).
    pose proof (allowance_unique _ _ _ _ Pt _ Pt2);lia.
  - dependent elimination P as [typ_lambda G Ann body A B da a b PA HR PAN PB HNB Pt].
    dependent elimination Q as [typ_lambda G Ann body' A2 B2 da2 a2 b2 PA2 HR2 PAN2 PB2 HNB2 Pt2].
    assert (EA : A=A2) by (eapply (proj1 script_unique);[exact HR|exact HR2]);subst A2.
    cbn [allowance] in HP|-*;pose proof (IHE _ _ Pt R (ltac:(lia)) _ Pt2).
    pose proof (allowance_unique _ _ _ _ PA _ PA2);lia.
  - dependent elimination P as [typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC HR HE].
    dependent elimination Q as [typ_application G f' u A2 B2 C2 du2 U2 a2 b2 dc2 PF2 PU2 PUN2 PA2 PB2 PC2 HNC2 HR2 HE2].
    pose proof (function_rank _ _ _ _ _ _ _ PF PA PB) as HF.
    pose proof (rank_reduction _ _ _ _ _ HF (ltac:(apply rtc_in;exact E))) as HF'.
    pose proof (function_rank _ _ _ _ _ _ _ PF2 PA2 PB2) as HF2.
    pose proof (rank_unique _ _ _ _ _ HF' HF2) as EG.
    cbn [allowance] in HP|-*.
    pose proof (IHE _ _ PF R (ltac:(lia)) _ PF2) as HAF.
    pose proof (allowance_unique _ _ _ _ PU _ PU2) as HAU.
    destruct (isLambda f') eqn:HL;[|lia].
    destruct (isLambda f) eqn:HL0;[lia|].
    pose proof (step_exposes _ _ _ E _ _ PF _ HF HL0 HL);lia.
  - dependent elimination P as [typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC HR HE].
    dependent elimination Q as [typ_application G f u' A2 B2 C2 du2 U2 a2 b2 dc2 PF2 PU2 PUN2 PA2 PB2 PC2 HNC2 HR2 HE2].
    pose proof (function_rank _ _ _ _ _ _ _ PF PA PB) as HF.
    pose proof (function_rank _ _ _ _ _ _ _ PF2 PA2 PB2) as HF2.
    pose proof (rank_unique _ _ _ _ _ HF HF2) as EG.
    cbn [allowance] in HP|-*.
    pose proof (IHE _ _ PU R (ltac:(lia)) _ PU2) as HAU.
    pose proof (allowance_unique _ _ _ _ PF _ PF2) as HAF.
    destruct (isLambda f);lia.
  - dependent elimination P as [typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC HR HE].
    cbn [allowance isLambda] in HP.
    exact (beta_bound _ _ _ _ _ _ _ _ _ _ R PF PU PUN PA HR (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) _ Q).
Qed.

Theorem bounded_reduct n t u : reduces_to nat n t u ->
  forall (G : Ctx nat n) T (P : typ G t T) R,allowance P<=R ->
  exists Q : typ G u T,allowance Q<=R.
Proof.
  intro E;induction E;intros G T P R HP;[exists P;exact HP|].
  destruct (step_preserves _ _ _ H _ _ P) as [Q].
  apply (IHE _ _ Q R),(allowance_step _ _ _ H _ _ P _ HP _ Q).
Qed.

End NormalizedAllowanceReduction.
Print Assumptions NormalizedAllowanceReduction.step_exposes.
Print Assumptions NormalizedAllowanceReduction.allowance_step.
Print Assumptions NormalizedAllowanceReduction.bounded_reduct.
