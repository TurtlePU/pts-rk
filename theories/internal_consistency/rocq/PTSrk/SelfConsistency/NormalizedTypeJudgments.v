(** Auxiliary finite typing data with raw annotated subjects and normal-form
    types. This is not the original source checker or target typing judgment.
    Source coverage must be constructed separately, including every explicit
    normalization and classifier field below. Readback fields are weak;
    original strong admission is a separate theorem, not weakened here. The
    application includes actual typing of its argument normal form. No source
    coverage or raw-subject normalization is assumed here. *)
From Stdlib Require Import Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts.

Module NormalizedTypeJudgments.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts.

Inductive wf : forall {n}, Ctx nat n -> Type :=
| wf_empty : wf ε
| wf_extend {n} (G : Ctx nat n) A a :
    typ G A (𝓤 a) -> normalb A=true -> wf (G & A)
with typ : forall {n}, Ctx nat n -> Term nat n -> Term nat n -> Type :=
| typ_sort {n} (G : Ctx nat n) i : wf G -> typ G (𝓤 i) (𝓤 0)
| typ_variable {n} (G : Ctx nat n) i : wf G -> typ G (var i) (G !! i)
| typ_product {n} (G : Ctx nat n) Ann B A da a b :
    typ G Ann (𝓤 a) -> readN Ann da=Some A ->
    typ (G & A) B (𝓤 b) -> typ G (Π Ann B) (𝓤 (Nat.max (S a) b))
| typ_lambda {n} (G : Ctx nat n) Ann t A B da a b :
    typ G Ann (𝓤 a) -> readN Ann da=Some A ->
    typ G A (𝓤 a) -> typ (G & A) B (𝓤 b) -> normalb B=true ->
    typ (G & A) t B -> typ G (lam Ann t) (Π A B)
| typ_application {n} (G : Ctx nat n) f u A B C du U a b dc :
    typ G f (Π A B) -> typ G u A -> typ G U A ->
    typ G A (𝓤 a) -> typ (G & A) B (𝓤 b) ->
    typ G C (𝓤 b) -> normalb C=true ->
    readN u du=Some U -> readN (subst B U) dc=Some C ->
    typ G (app f u) C.

Scheme wf_induction := Induction for wf Sort Prop
with typ_induction := Induction for typ Sort Prop.
Combined Scheme judgment_induction from wf_induction,typ_induction.

Lemma normal_rename k n (rho : Fin k -> Fin n) (t : Term nat k) :
  normalb t=true -> normalb (rename rho t)=true.
Proof.
  intro H; pose proof (proj2 (quote_normal _ _ H)) as E.
  assert (ER : readN (rename rho t) (quote t)=Some (rename rho t)).
  { rewrite (proj1 readback_rename),E; reflexivity. }
  exact (proj1 (proj1 readback_formed _ _ _ _ ER)).
Qed.

Definition normal_context {n} (G : Ctx nat n) := forall i,normalb (G !! i)=true.

Theorem judgment_normality :
  (forall n (G : Ctx nat n), wf G -> normal_context G) /\
  (forall n (G : Ctx nat n) t T, typ G t T -> normal_context G /\ normalb T=true).
Proof.
  apply judgment_induction.
  - intros i; dependent elimination i.
  - intros n G A a HA [HG HUA] HN i; dependent elimination i as [fzero|fsucc i];
      cbn [index]; unfold shift; apply normal_rename; [exact HN|apply HG].
  - intros n G i HG IH; split; [exact IH|reflexivity].
  - intros n G i HG IH; split; [exact IH|apply IH].
  - intros n G Ann B A da a b HA [HG HUA] HR HB IH; split; [exact HG|reflexivity].
  - intros n G Ann t A B da a b HAnn [HG HU] HR HA IHA HB IHB HNB HT IHT.
    split; [exact HG|]; cbn [normalb].
    rewrite (proj1 (proj1 readback_formed _ _ _ _ HR)),HNB; reflexivity.
  - intros n G f u A B C du U a b dc HF [HG HN] HU IHU HUN IHUN HA IHA HB IHB HT IHT HC HR HE.
    split; assumption.
Qed.

Corollary type_normal n (G : Ctx nat n) t T : typ G t T -> normalb T=true.
Proof. intro H; exact (proj2 (proj2 judgment_normality _ _ _ _ H)). Qed.

Theorem judgment_unique :
  (forall n (G : Ctx nat n), wf G -> True) /\
  (forall n (G : Ctx nat n) t T, typ G t T -> forall U,typ G t U -> T=U).
Proof.
  apply judgment_induction.
  - exact I.
  - intros; exact I.
  - intros n G i HG IH U Q; dependent elimination Q; reflexivity.
  - intros n G i HG IH U Q; dependent elimination Q; reflexivity.
  - intros n G Ann B A da a b PA IHA HR PB IHB U Q.
    dependent elimination Q as [typ_product G Ann B A2 da2 a2 b2 PA2 HR2 PB2].
    assert (A=A2) by (eapply (proj1 script_unique); [exact HR|exact HR2]); subst A2.
    pose proof (IHA _ PA2) as EA; pose proof (IHB _ PB2) as EB.
    inversion EA; inversion EB; reflexivity.
  - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT U Q.
    dependent elimination Q as [typ_lambda G Ann t A2 B2 da2 a2 b2 PAnn2 HR2 PA2 PB2 HNB2 PT2].
    assert (A=A2) by (eapply (proj1 script_unique); [exact HR|exact HR2]); subst A2.
    now rewrite (IHT _ PT2).
  - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR HE T Q.
    dependent elimination Q as [typ_application G f u A2 B2 C2 du2 U2 a2 b2 dc2
      PF2 PU2 PUN2 PA2 PB2 PC2 HNC2 HR2 HE2].
    pose proof (IHF _ PF2) as EP; injection EP as EA EB; subst A2 B2.
    assert (U=U2) by (eapply (proj1 script_unique); [exact HR|exact HR2]); subst U2.
    eapply (proj1 script_unique); [exact HE | exact HE2].
Qed.

Corollary type_unique n (G : Ctx nat n) t A B : typ G t A -> typ G t B -> A=B.
Proof. intros P Q; exact (proj2 judgment_unique _ _ _ _ P _ Q). Qed.

Corollary grade_unique n (G : Ctx nat n) t a b :
  typ G t (𝓤 a) -> typ G t (𝓤 b) -> a=b.
Proof. intros P Q; pose proof (type_unique _ _ _ _ _ P Q) as E; now injection E. Qed.

End NormalizedTypeJudgments.
Print Assumptions NormalizedTypeJudgments.judgment_normality.
Print Assumptions NormalizedTypeJudgments.type_normal.
Print Assumptions NormalizedTypeJudgments.judgment_unique.
Print Assumptions NormalizedTypeJudgments.type_unique.
Print Assumptions NormalizedTypeJudgments.grade_unique.
