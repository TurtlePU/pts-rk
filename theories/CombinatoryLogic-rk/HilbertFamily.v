From Stdlib Require Import Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import Core ProductCatalogue IdentityCatalogue
  CatalogueHilbert ContextualHilbert HilbertAbstraction.
Module HilbertFamily.
Import ContextualHilbert HilbertAbstraction.
Local Abbreviation v0 := (var fzero).
Local Abbreviation v1 := (var (fsucc fzero)).

Definition constant_family_sort {n} {Γ : Ctx nat n} {D d}
  (dD : Derivation Γ D (𝓤 d)) e :
  Derivation Γ (Π D (𝓤 e)) (𝓤 (S d)).
Proof.
  pose (u := context_universe (derivation_context dD)).
  pose (h := product_formation dD (constant_abstract dD (u 0) (u e))).
  exact h.
Defined.

Lemma double_shifted_once {n} (A : Term nat n) F :
  shift (shift (lam A F)) $ v1 ↠ᵝ shift F.
Proof.
  change (rename fsucc (shift (lam A F) $ v0) ↠ᵝ rename fsucc F).
  apply rename_rtc, shifted_lambda_beta.
Qed.

(** Compose an existing dependent family function with an actual source
    argument function. No lambda-abstraction derivation is a premise. *)
Definition postcompose_reduced {n} {Γ : Ctx nat n} {A D F f g Tf a d e}
  (dA : Derivation Γ A (𝓤 a)) (dD : Derivation Γ D (𝓤 d))
  (dF : Derivation Γ F (Π D (𝓤 e)))
  (df : Derivation Γ f Tf)
  (dg : Derivation Γ g (Π A (shift D)))
  (Hf : Π D (shift F $ v0) ↠ᵝ Tf) :
  Derivation Γ (lam A (shift f $ (shift g $ v0)))
    (Π A (shift F $ (shift g $ v0))).
Proof.
  pose (u := context_universe (derivation_context dA)).
  pose (dB := constant_abstract dA (u d) dD).
  pose (dC := constant_abstract dA (constant_family_sort dD e) dF).
  pose (df' := constant_abstract dA (h_subject_reduction (product_family dD dF) Hf) df).
  assert (HC : binary_family_type A (lam A (shift D)) e ↠ᵝ
    Π A (shift (Π D (𝓤 e)))).
  { unfold binary_family_type, shift. cbn. apply Π_cong_r, Π_cong_l.
    apply shifted_lambda_beta. }
  assert (HF : application_function_type A (lam A (shift D)) (lam A (shift F)) ↠ᵝ
    Π A (shift (Π D (shift F $ v0)))).
  { unfold application_function_type. apply Π_cong_r.
    transitivity (Π (shift D) (shift (shift (lam A (shift F))) $ v1 $ v0)).
    - apply Π_cong_l, shifted_lambda_beta.
    - change (Π (shift D) (shift (shift (lam A (shift F))) $ v1 $ v0) ↠ᵝ
        Π (shift D) (rename (weak fsucc) (shift F) $ v0)).
      apply Π_cong_r, app_cong_l.
      transitivity (shift (shift F)); [apply double_shifted_once|].
      unfold shift. rewrite !rename_comp. reflexivity. }
  assert (HG : application_argument_type A (lam A (shift D)) ↠ᵝ Π A (shift D)).
  { apply Π_cong_r, shifted_lambda_beta. }
  assert (HF' : application_function_type A (lam A (shift D)) (lam A (shift F)) ↠ᵝ
    Π A (shift Tf)).
  { transitivity (Π A (shift (Π D (shift F $ v0)))); [exact HF|].
    apply Π_cong_r, rename_rtc, Hf. }
  pose (h := substitution_apply_reduced dA dB dC df' dg HC HF' HG).
  pose (h' := h_subject_reduction h
    (substitution_abstract_beta a d e A (lam A (shift D)) (lam A (shift F))
      (lam A (shift f)) g)).
  eapply h_type_reduction.
  - eapply h_subject_reduction; [exact h'|].
    apply λ_cong_r, app_cong_l, shifted_lambda_beta.
  - unfold application_result_type. apply Π_cong_r, app_cong_l, shifted_lambda_beta.
Defined.

Lemma shift_constant {n} (A E : Term nat n) :
  shift (lam A (shift E)) = lam (shift A) (shift (shift E)).
Proof. unfold shift; cbn. now rewrite !rename_comp. Qed.

Lemma constant_applied_beta {n} (A E x : Term nat n) :
  lam A (shift E) $ x ↠ᵝ E.
Proof.
  eapply rtc_step; [apply step_beta|].
  unfold subst, shift. autorewrite with syntax. reflexivity.
Qed.

Definition postcompose_constant {n} {Γ : Ctx nat n} {A D E f g a d e}
  (dA : Derivation Γ A (𝓤 a)) (dD : Derivation Γ D (𝓤 d))
  (dE : Derivation Γ E (𝓤 e))
  (df : Derivation Γ f (Π D (shift E)))
  (dg : Derivation Γ g (Π A (shift D))) :
  Derivation Γ (lam A (shift f $ (shift g $ v0))) (Π A (shift E)).
Proof.
  pose (u := context_universe (derivation_context dA)).
  pose (dF := constant_abstract dD (u e) dE).
  assert (Hf : Π D (shift (lam D (shift E)) $ v0) ↠ᵝ Π D (shift E)).
  { apply Π_cong_r, shifted_lambda_beta. }
  pose (h := postcompose_reduced dA dD dF df dg Hf).
  eapply h_type_reduction; [exact h|].
  apply Π_cong_r. rewrite shift_constant. apply constant_applied_beta.
Defined.

Lemma i6_applied_beta {n} b c (t : Term nat n) :
  IdentityCatalogue.subject (IdentityCatalogue.I6 b c) $ t ↠ᵝ Π t (𝓤 c).
Proof. cbn. eapply rtc_step; [apply step_beta|]. reflexivity. Qed.

Lemma i7_applied_beta {n} b c (t : Term nat n) :
  IdentityCatalogue.subject (IdentityCatalogue.I7 b c) $ t ↠ᵝ lam t (𝓤 c).
Proof. cbn. eapply rtc_step; [apply step_beta|]. reflexivity. Qed.

Definition sort_product_family {n} {Γ : Ctx nat n} {A B a b}
  (dA : Derivation Γ A (𝓤 a)) (dB : Derivation Γ B (Π A (𝓤 b))) c :
  Derivation Γ (lam A (Π (shift B $ v0) (𝓤 c))) (Π A (𝓤 (S b))).
Proof.
  pose (D := derivation_context dA).
  pose (u := context_universe D).
  pose proof (context_scheme D (CatalogueHilbert.Identity (IdentityCatalogue.I6 b c))) as h.
  change (Derivation Γ (IdentityCatalogue.subject (IdentityCatalogue.I6 b c))
    (Π (𝓤 b) (𝓤 (S b)))) in h.
  pose (e := postcompose_constant dA (u b) (u (S b)) h dB).
  eapply h_subject_reduction; [exact e|].
  apply λ_cong_r, i6_applied_beta.
Defined.

Definition sort_lambda_family {n} {Γ : Ctx nat n} {A B a b}
  (dA : Derivation Γ A (𝓤 a)) (dB : Derivation Γ B (Π A (𝓤 b))) c :
  Derivation Γ (lam A (lam (shift B $ v0) (𝓤 c)))
    (Π A (Π (shift B $ v0) (𝓤 0))).
Proof.
  pose (D := derivation_context dA).
  pose (u := context_universe D).
  pose (Q := @IdentityCatalogue.subject n (IdentityCatalogue.I6 b 0)).
  pose proof (context_scheme D (CatalogueHilbert.Identity (IdentityCatalogue.I6 b 0))) as dQ.
  change (Derivation Γ Q (Π (𝓤 b) (𝓤 (S b)))) in dQ.
  pose proof (context_scheme D (CatalogueHilbert.Identity (IdentityCatalogue.I7 b c))) as h.
  change (Derivation Γ (IdentityCatalogue.subject (IdentityCatalogue.I7 b c))
    (Π (𝓤 b) (Π v0 (𝓤 0)))) in h.
  assert (Hf : Π (𝓤 b) (shift Q $ v0) ↠ᵝ Π (𝓤 b) (Π v0 (𝓤 0))).
  { apply Π_cong_r, i6_applied_beta. }
  pose proof (postcompose_reduced dA (u b) dQ h dB Hf) as e.
  eapply h_type_reduction.
  - eapply h_subject_reduction; [exact e|]. apply λ_cong_r, i7_applied_beta.
  - apply Π_cong_r, i6_applied_beta.
Defined.


Lemma p3_applied_beta {n} b c d (t : Term nat n) :
  ProductCatalogue.subject (ProductCatalogue.P3 b c d) $ t ↠ᵝ
  Π (Π t (𝓤 c)) (𝓤 d).
Proof. cbn. eapply rtc_step; [apply step_beta|]. reflexivity. Qed.

Definition product_head_family {n} {Γ : Ctx nat n} {A B a b}
  (dA : Derivation Γ A (𝓤 a)) (dB : Derivation Γ B (Π A (𝓤 b))) c :
  Derivation Γ (lam A (Core.product b c $ (shift B $ v0)))
    (Π A (Π (Π (shift B $ v0) (𝓤 c)) (𝓤 (Nat.max (S b) c)))).
Proof.
  pose (D := derivation_context dA).
  pose (u := context_universe D).
  pose (Q := @ProductCatalogue.subject n (ProductCatalogue.P3 b c (Nat.max (S b) c))).
  pose proof (context_scheme D (CatalogueHilbert.Product
    (ProductCatalogue.P3 b c (Nat.max (S b) c)))) as dQ.
  change (Derivation Γ Q (Π (𝓤 b) (𝓤 (S (S b))))) in dQ.
  pose (h := product_atom D b c).
  assert (Hf : Π (𝓤 b) (shift Q $ v0) ↠ᵝ Core.product_type b c).
  { apply Π_cong_r, p3_applied_beta. }
  pose proof (postcompose_reduced dA (u b) dQ h dB Hf) as e.
  change (Derivation Γ (lam A (Core.product b c $ (shift B $ v0)))
    (Π A (shift Q $ (shift B $ v0)))) in e.
  eapply h_type_reduction; [exact e|]. apply Π_cong_r, p3_applied_beta.
Defined.

(** The S function-domain family is constructible from the ACTUAL A/B/C
    arguments. In particular no derivation of the desired lambda is assumed. *)
Definition dependent_product_family {n} {Γ : Ctx nat n} {A B C a b c}
  (dA : Derivation Γ A (𝓤 a)) (dB : Derivation Γ B (Π A (𝓤 b)))
  (dC : Derivation Γ C (binary_family_type A B c)) :
  Derivation Γ
    (lam A (Π (shift B $ v0) (shift (shift C) $ v1 $ v0)))
    (Π A (𝓤 (Nat.max (S b) c))).
Proof.
  pose (Q := Π (shift B $ v0) (𝓤 c)).
  pose (dQ := sort_product_family dA dB c).
  pose (dR := sort_lambda_family dA dQ (Nat.max (S b) c)).
  assert (dR' : Derivation Γ (lam A (lam Q (𝓤 (Nat.max (S b) c))))
    (Π A (Π Q (𝓤 0)))).
  { eapply h_type_reduction.
    - eapply h_subject_reduction; [exact dR|].
      apply λ_cong_r, λ_cong_l, shifted_lambda_beta.
    - apply Π_cong_r, Π_cong_l, shifted_lambda_beta. }
  pose (df := product_head_family dA dB c).
  assert (HC : binary_family_type A (lam A Q) 0 ↠ᵝ Π A (Π Q (𝓤 0))).
  { apply Π_cong_r, Π_cong_l, shifted_lambda_beta. }
  assert (HF : application_function_type A (lam A Q)
    (lam A (lam Q (𝓤 (Nat.max (S b) c)))) ↠ᵝ
    Π A (Π Q (𝓤 (Nat.max (S b) c)))).
  { apply Π_cong_r. transitivity (Π Q
      (shift (shift (lam A (lam Q (𝓤 (Nat.max (S b) c))))) $ v1 $ v0)).
    - apply Π_cong_l, shifted_lambda_beta.
    - apply Π_cong_r, double_shifted_lambda_beta. }
  assert (HG : application_argument_type A (lam A Q) ↠ᵝ binary_family_type A B c).
  { apply Π_cong_r, shifted_lambda_beta. }
  pose (h := substitution_apply_reduced dA dQ dR' df dC HC HF HG).
  pose (h' := h_subject_reduction h
    (substitution_abstract_beta a (S b) 0 A (lam A Q)
      (lam A (lam Q (𝓤 (Nat.max (S b) c))))
      (lam A (Core.product b c $ (shift B $ v0))) C)).
  eapply h_type_reduction.
  - eapply h_subject_reduction; [exact h'|].
    apply λ_cong_r. transitivity (Core.product b c $ (shift B $ v0) $ (shift C $ v0)).
    + apply app_cong_l, shifted_lambda_beta.
    + exact (Core.product_beta b c (shift B $ v0) (shift C $ v0)).
  - unfold application_result_type. apply Π_cong_r.
    transitivity (lam Q (𝓤 (Nat.max (S b) c)) $ (shift C $ v0)).
    + apply app_cong_l, shifted_lambda_beta.
    + exact (constant_applied_beta Q (𝓤 (Nat.max (S b) c)) (shift C $ v0)).
Defined.

Print Assumptions product_head_family.
Print Assumptions dependent_product_family.
Print Assumptions postcompose_reduced.
Print Assumptions postcompose_constant.
Print Assumptions sort_product_family.
Print Assumptions sort_lambda_family.
End HilbertFamily.
