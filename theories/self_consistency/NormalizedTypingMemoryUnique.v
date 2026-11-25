(** Auxiliary proof choices affect weak scripts, not the retained term
    memory, field maximum or constructor count. No proof irrelevance axiom
    is used: the existing normal-type/readback uniqueness aligns each field. *)
From Stdlib Require Import Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadback
  NormalizationReadbackScripts NormalizedTypeJudgments NormalizedTypeStructure
  NormalizedTypingMemory.
Module NormalizedTypingMemoryUnique.
Import PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypingMemory.NormalizedTypingMemory.

Definition context_same {n G} (P Q:@wf n G):=
  context_memory P=context_memory Q /\ context_fields P=context_fields Q /\ wf_size P=wf_size Q.
Definition typing_same {n G t T U} (P:@typ n G t T) (Q:@typ n G t U):=
  typing_memory P=typing_memory Q /\ typing_fields P=typing_fields Q /\ typ_size P=typ_size Q.

Ltac finish_shape :=
  unfold context_same,typing_same in *;
  repeat match goal with H:_ /\ _ |- _=>destruct H end;
  cbn [context_memory typing_memory context_fields typing_fields wf_size typ_size];
  repeat split;congruence.

Theorem unique :
  (forall n (G:Ctx nat n) (P:wf G),forall Q,context_same P Q) /\
  (forall n (G:Ctx nat n) t T (P:typ G t T),forall U (Q:typ G t U),typing_same P Q).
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

Corollary typing_memory_unique n (G:Ctx nat n) t T (P Q:typ G t T) :
  typing_memory P=typing_memory Q.
Proof. exact (proj1 (proj2 unique _ _ _ _ P _ Q)). Qed.
Corollary typing_fields_unique n (G:Ctx nat n) t T (P Q:typ G t T) :
  typing_fields P=typing_fields Q.
Proof. exact (proj1 (proj2 (proj2 unique _ _ _ _ P _ Q))). Qed.
Corollary typing_size_unique n (G:Ctx nat n) t T (P Q:typ G t T) :
  typ_size P=typ_size Q.
Proof. exact (proj2 (proj2 (proj2 unique _ _ _ _ P _ Q))). Qed.
End NormalizedTypingMemoryUnique.
Print Assumptions NormalizedTypingMemoryUnique.unique.
Print Assumptions NormalizedTypingMemoryUnique.typing_memory_unique.
Print Assumptions NormalizedTypingMemoryUnique.typing_fields_unique.
Print Assumptions NormalizedTypingMemoryUnique.typing_size_unique.
