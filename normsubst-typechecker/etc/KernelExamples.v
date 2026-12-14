(** Independent checks of the manuscript examples in the original PTSrk judgement. *)
From PTSrk Require Import Syntax Context AbstractRewriting Reduction Typing DefEq Inversions Ranks.

Definition identity : Term nat 0 := lam (𝓤 0) (lam (var fzero) (var fzero)).
Definition identity_type : Term nat 0 := Π (𝓤 0) (Π (var fzero) (var (fsucc fzero))).

Lemma universe {n} (Γ : Ctx nat n) k : Γ ⊢ 𝓤 k ⇐ 𝓤 0.
Proof. apply typ_𝓤. reflexivity. Qed.

Example identity_typed : ε ⊢ identity ⇐ identity_type.
Proof.
  unfold identity, identity_type. eapply typ_λ with (ℓ := 0); [apply universe |].
  eapply typ_λ with (ℓ := 0).
  - exact (@typ_var nat RankSorts 1 (ε & 𝓤 0) fzero).
  - exact (@typ_var nat RankSorts 2 (ε & 𝓤 0 & var fzero) fzero).
Qed.

Lemma specialized k : ε ⊢ identity $ 𝓤 k ⇐ Π (𝓤 k) (𝓤 k).
Proof.
  exact (@typ_app nat RankSorts 0 ε identity (Π (var fzero) (var (fsucc fzero)))
                  (𝓤 k) (𝓤 0) identity_typed (universe ε k)).
Qed.

Example applied_identity k : ε ⊢ (identity $ 𝓤 0) $ 𝓤 k ⇐ 𝓤 0.
Proof.
  exact (@typ_app nat RankSorts 0 ε _ (𝓤 0) (𝓤 k) (𝓤 0) (specialized 0) (universe ε k)).
Qed.

Example wrong_domain k j (T : Term nat 0) : ~ (ε ⊢ (identity $ 𝓤 (S k)) $ 𝓤 j ⇐ T).
Proof.
  intro H. destruct (app_inversion RankSorts _ _ _ H) as (A & B & F & X & _).
  pose proof (uniqueness_of_typing ε _ _ _ (specialized (S k)) F) as P.
  destruct (equiv_Π_inversion _ _ _ _ P) as [D _].
  pose proof (uniqueness_of_typing ε _ _ _ X (universe ε j)) as E.
  assert (contra : @def_equiv nat 0 (𝓤 (S k)) (𝓤 0)) by (transitivity A; assumption).
  apply equiv_𝓤_inversion in contra. discriminate.
Qed.

Example capture_under_lambda :
  @step nat 0 (lam (𝓤 0) (lam (𝓤 0) (lam (𝓤 0) (var (fsucc fzero))) $ var fzero))
               (lam (𝓤 0) (lam (𝓤 0) (var (fsucc fzero)))).
Proof. apply step_lam_right. apply step_beta. Qed.

Print Assumptions applied_identity.
Print Assumptions wrong_domain.
Print Assumptions capture_under_lambda.
