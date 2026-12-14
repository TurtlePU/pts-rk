(** Actual scopes of every auxiliary typing/context premise. These maxima
    are independent of proof choices and include scopes reached only inside
    retained classifier evidence. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedTypeJudgments
  NormalizedTypeStructure NormalizedHereditarySubstitution NormalizedLeanMemory MemoryScopeCoverage.
Module NormalizedScopeFields.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalizedLeanMemory.NormalizedLeanMemory MemoryScopeCoverage.MemoryScopeCoverage.

Fixpoint context_scopes {n G} (W:@wf n G):nat:=
  match W with
  | wf_empty=>0
  | @wf_extend n _ _ _ PA _=>Nat.max (S n) (typing_scopes PA)
  end
with typing_scopes {n G t T} (P:@typ n G t T):nat:=
  Nat.max n (match P with
  | typ_sort _ _ W | typ_variable _ _ W=>context_scopes W
  | typ_product _ _ _ _ _ _ _ PA _ PB=>Nat.max (typing_scopes PA) (typing_scopes PB)
  | typ_lambda _ _ _ _ _ _ _ _ PAnn _ PA PB _ Pt=>
      Nat.max (typing_scopes PAnn) (Nat.max (typing_scopes PA)
        (Nat.max (typing_scopes PB) (typing_scopes Pt)))
  | typ_application _ _ _ _ _ _ _ _ _ _ _ Pf Pu PUN PA PB PC _ _ _=>
      Nat.max (typing_scopes Pf) (Nat.max (typing_scopes Pu)
        (Nat.max (typing_scopes PUN) (Nat.max (typing_scopes PA)
          (Nat.max (typing_scopes PB) (typing_scopes PC)))))
  end).

Lemma typing_root n (G:Ctx nat n) t T (P:typ G t T): n<=typing_scopes P.
Proof. destruct P;cbn [typing_scopes];lia. Qed.
Lemma context_root n (G:Ctx nat n) (W:wf G):n<=context_scopes W.
Proof. destruct W;cbn [context_scopes];lia. Qed.
Ltac finish_shape :=
  cbn [context_scopes typing_scopes];congruence.

Theorem unique :
  (forall n (G:Ctx nat n) (P:wf G),forall Q:wf G,context_scopes P=context_scopes Q) /\
  (forall n (G:Ctx nat n) t T (P:typ G t T),forall U (Q:typ G t U),typing_scopes P=typing_scopes Q).
Proof.
  apply judgment_induction.
  - intro Q;dependent elimination Q;finish_shape.
  - intros n G A a PA IH HA Q;dependent elimination Q as [wf_extend G A b PB HB].
    assert (a=b) by (eapply grade_unique;eassumption);subst b.
    pose proof (IH _ PB);finish_shape.
  - intros n G i W IH U Q;dependent elimination Q as [typ_sort G i V].
    pose proof (IH V);finish_shape.
  - intros n G i W IH U Q;dependent elimination Q as [typ_variable G i V].
    pose proof (IH V);finish_shape.
  - intros n G Ann B A da a b PA IHA HR PB IHB V Q.
    dependent elimination Q as [typ_product G Ann B A2 da2 a2 b2 PA2 HR2 PB2].
    assert (A=A2) by (eapply (proj1 script_unique);[exact HR|exact HR2]);subst A2.
    assert (a=a2) by (eapply grade_unique;eassumption);subst a2.
    assert (b=b2) by (eapply grade_unique;eassumption);subst b2.
    pose proof (IHA _ PA2);pose proof (IHB _ PB2);finish_shape.
  - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt V Q.
    dependent elimination Q as [typ_lambda G Ann t A2 B2 da2 a2 b2 PAnn2 HR2 PA2 PB2 HNB2 Pt2].
    assert (A=A2) by (eapply (proj1 script_unique);[exact HR|exact HR2]);subst A2.
    assert (B=B2) by (eapply type_unique;eassumption);subst B2.
    assert (a=a2) by (eapply grade_unique;eassumption);subst a2.
    assert (b=b2) by (eapply grade_unique;eassumption);subst b2.
    pose proof (IHAnn _ PAnn2);pose proof (IHA _ PA2);pose proof (IHB _ PB2);pose proof (IHt _ Pt2);finish_shape.
  - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR EC V Q.
    dependent elimination Q as [typ_application G f u A2 B2 C2 du2 U2 a2 b2 dc2
      Pf2 Pu2 PUN2 PA2 PB2 PC2 HNC2 HR2 EC2].
    pose proof (type_unique _ _ _ _ _ Pf Pf2) as E;injection E as EA EB;subst A2 B2.
    assert (U=U2) by (eapply (proj1 script_unique);[exact HR|exact HR2]);subst U2.
    assert (C=C2) by (eapply (proj1 script_unique);[exact EC|exact EC2]);subst C2.
    assert (a=a2) by (eapply grade_unique;eassumption);subst a2.
    assert (b=b2) by (eapply grade_unique;eassumption);subst b2.
    pose proof (IHf _ Pf2);pose proof (IHu _ Pu2);pose proof (IHUN _ PUN2);
      pose proof (IHA _ PA2);pose proof (IHB _ PB2);pose proof (IHC _ PC2);finish_shape.
Qed.


Corollary actual_context n (G:Ctx nat n) (P Q:wf G):context_scopes P=context_scopes Q.
Proof. apply (proj1 unique). Qed.
Corollary actual_typing n (G:Ctx nat n) t T U (P:typ G t T) (Q:typ G t U):
  typing_scopes P=typing_scopes Q.
Proof. apply (proj2 unique). Qed.

Theorem complete_scopes : forall n (G:Ctx nat n) t T (P:typ G t T),
  normalb t=true -> forall (W:wf G) K,context_scopes W<=K ->
  scopes (lean P)<=K -> typing_scopes P<=K.
Proof.
  assert (H:(forall n (G:Ctx nat n),wf G->True) /\
    (forall n (G:Ctx nat n) t T (P:typ G t T),
      normalb t=true -> forall (W:wf G) K,context_scopes W<=K ->
      scopes (lean P)<=K -> typing_scopes P<=K)).
  { apply judgment_induction.
    - intros;exact I.
    - intros;exact I.
    - intros n G i V IV HN W K HW HM.
      cbn [lean scopes typing_scopes] in *;rewrite (actual_context _ _ V W);lia.
    - intros n G i V IV HN W K HW HM.
      cbn [lean scopes typing_scopes] in *;rewrite (actual_context _ _ V W);lia.
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB HN W K HW HM.
      apply andb_true_iff in HN as [HAnn HB].
      assert (EA:Ann=A) by (eapply normal_read_identity;eassumption);subst A.
      pose proof (root_scope _ (lean PAnn));pose proof (root_scope _ (lean PB)).
      cbn [lean scopes] in HM.
      assert (HA:typing_scopes PAnn<=K) by (apply (IHAnn HAnn W K HW);lia).
      assert (HB':typing_scopes PB<=K).
      { apply (IHB HB (wf_extend G Ann a PAnn HAnn) K);cbn [context_scopes];lia. }
      cbn [typing_scopes];lia.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt HN W K HW HM.
      apply andb_true_iff in HN as [HAnn Ht].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
      pose proof (root_scope _ (lean PB)).
      cbn [lean scopes] in HM.
      assert (HA:typing_scopes PA<=K) by (apply (IHA HNA W K HW);lia).
      assert (HAnn':typing_scopes PAnn<=K) by (apply (IHAnn HAnn W K HW);lia).
      pose (WN:=wf_extend G A a PA HNA).
      assert (HWN:context_scopes WN<=K) by (unfold WN;cbn [context_scopes];lia).
      assert (HB':typing_scopes PB<=K) by (apply (IHB HNB WN K HWN);lia).
      assert (Ht':typing_scopes Pt<=K) by (apply (IHt Ht WN K HWN);lia).
      cbn [typing_scopes];lia.
    - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR EC HN W K HW HM.
      change (normalb f && normalb u && negb (isLambda f)=true) in HN.
      repeat rewrite andb_true_iff in HN;destruct HN as [[Hf Hu] HL].
      pose proof (type_normal _ _ _ _ Pu) as HNA.
      pose proof (type_normal _ _ _ _ Pf) as HNAB;apply andb_true_iff in HNAB as [_ HNB].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNU.
      pose proof (root_scope _ (lean PB)).
      cbn [lean scopes] in HM.
      assert (HA:typing_scopes PA<=K) by (apply (IHA HNA W K HW);lia).
      pose (WN:=wf_extend G A a PA HNA).
      assert (HWN:context_scopes WN<=K) by (unfold WN;cbn [context_scopes];lia).
      assert (HB:typing_scopes PB<=K) by (apply (IHB HNB WN K HWN);lia).
      assert (HF:typing_scopes Pf<=K) by (apply (IHf Hf W K HW);lia).
      assert (HU:typing_scopes Pu<=K) by (apply (IHu Hu W K HW);lia).
      assert (HUN:typing_scopes PUN<=K) by (apply (IHUN HNU W K HW);lia).
      assert (HC:typing_scopes PC<=K) by (apply (IHC HNC W K HW);lia).
      cbn [typing_scopes];lia.
  }
  exact (proj2 H).
Qed.
End NormalizedScopeFields.
Print Assumptions NormalizedScopeFields.typing_root.
Print Assumptions NormalizedScopeFields.context_root.
Print Assumptions NormalizedScopeFields.unique.
Print Assumptions NormalizedScopeFields.actual_context.
Print Assumptions NormalizedScopeFields.actual_typing.
Print Assumptions NormalizedScopeFields.complete_scopes.
