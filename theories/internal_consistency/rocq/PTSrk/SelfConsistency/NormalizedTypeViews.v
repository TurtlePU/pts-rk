(** Local grade extraction from the auxiliary normalized-type data. The
    returned typing objects are actual finite fields of that data. These
    are not yet original-source or original-checker transport theorems. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedTypeJudgments.

Module NormalizedTypeViews.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments.

Record ProductParts n (G : Ctx nat n) A B s : Type := {
  domain_grade : nat;
  codomain_grade : nat;
  domain_type : typ G A (𝓤 domain_grade);
  codomain_type : typ (G & A) B (𝓤 codomain_grade);
  product_grade : s=Nat.max (S domain_grade) codomain_grade
}.

Definition product_parts n (G : Ctx nat n) A B s
  (HP : typ G (Π A B) (𝓤 s)) (HA : normalb A=true) : ProductParts n G A B s.
Proof.
  dependent elimination HP as [typ_product G A B AN da a b PA HR PB].
  match goal with H : readN ?t ?d=Some ?v |- _ =>
    assert (E : t=v) by (eapply (proj1 script_unique);
      [exact (proj2 (quote_normal _ _ HA))|exact H]); subst v
  end.
  econstructor; [eassumption|eassumption|reflexivity].
Defined.

Record LambdaInputs n (G : Ctx nat n) Ann body A B k : Type := {
  lambda_grade : nat;
  lambda_certificate : NCert;
  lambda_annotation : typ G Ann (𝓤 lambda_grade);
  lambda_domain : typ G A (𝓤 lambda_grade);
  lambda_body : typ (G & A) body B;
  lambda_read : readN Ann lambda_certificate=Some A;
  lambda_grade_bound : lambda_grade<=k
}.

Definition lambda_inputs k n (G : Ctx nat n) Ann body A B s
  (HF : typ G (lam Ann body) (Π A B)) (HP : typ G (Π A B) (𝓤 s))
  (HS : s<=S k) : LambdaInputs n G Ann body A B k.
Proof.
  dependent elimination HF as [typ_lambda G Ann body A B da a b PAnn HR PA PB HNB PT].
  match goal with H : readN ?t ?d=Some ?v |- _ =>
    pose proof (proj1 (proj1 readback_formed _ _ _ _ H)) as HN
  end.
  destruct (product_parts _ _ _ _ _ HP HN) as [a' b' PA2 PB2 ES].
  econstructor; try eassumption.
  pose proof (grade_unique _ _ _ _ _ PA PA2) as EG.
  pose proof (Nat.le_max_l (S a') b'); lia.
Defined.

Record ClassifierBelow n (G : Ctx nat n) T r : Type := {
  classifier_grade : nat;
  classifier_type : typ G T (𝓤 classifier_grade);
  classifier_bound : classifier_grade<=r
}.

Definition application_classifier n (G : Ctx nat n) f u T A B s
  (PT : typ G (app f u) T) (PF : typ G f (Π A B))
  (HP : typ G (Π A B) (𝓤 s)) : ClassifierBelow n G T s.
Proof.
  dependent elimination PT as [typ_application G f u A2 B2 C2 du U2 a2 b2 dc2
    PF2 PU2 PUN2 PA2 PB2 PC2 HNC HR HE].
  pose proof (type_unique _ _ _ _ _ PF2 PF) as EP.
  injection EP as EA EB; subst A2 B2.
  pose proof (type_normal _ _ _ _ PF) as HN.
  apply andb_true_iff in HN as [HA HB].
  destruct (product_parts _ _ _ _ _ HP HA) as [a' b' PA3 PB3 ES].
  econstructor; [exact PC2|].
  pose proof (grade_unique _ _ _ _ _ PB2 PB3) as EG.
  pose proof (Nat.le_max_r (S a') b'); lia.
Defined.

Definition variable_classifier n (G : Ctx nat n) i T a
  (PV : typ G (var i) T) (PD : typ G (G !! i) (𝓤 a)) : typ G T (𝓤 a).
Proof. dependent elimination PV; exact PD. Defined.

End NormalizedTypeViews.
Print Assumptions NormalizedTypeViews.product_parts.
Print Assumptions NormalizedTypeViews.lambda_inputs.
Print Assumptions NormalizedTypeViews.application_classifier.
Print Assumptions NormalizedTypeViews.variable_classifier.
