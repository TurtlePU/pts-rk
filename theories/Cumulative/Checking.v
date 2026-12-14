From Stdlib Require Import PeanoNat.
From PTSrk.PTS Require Import Preservation.
Require Import PTSrk.Cumulative.Rules.

(** Asking for arbitrary high ranks after normalizing the SUBJECT is unsound.
    The variable at the head of the lambda body has one declared classifier. *)
Definition sealed {n} : Term nat n := (lam (𝓤 1) (var fzero)) $ P.

Theorem sealed_spectrum {n} (G : Ctx nat n) k :
  extended G sealed (𝓤 k) <-> k = 1.
Proof.
  split.
  - intros h. destruct (app_inversion cumulative _ _ _ h) as [A [B [fn [arg e]]]].
    destruct (λ_inversion cumulative _ _ _ fn) as [r [T [_ [body eqpi]]]].
    destruct (equiv_Π_inversion _ _ _ _ eqpi) as [_ cod].
    pose proof (var_inversion cumulative _ _ body) as v.
    apply (@equiv_𝓤_inversion nat n k 1). etransitivity; [exact e |].
    assert (bc : B =ᵝ 𝓤 1) by (transitivity T; assumption).
    exact (replace_equiv _ _ _ bc).
  - intros ->. exact (@typ_app nat cumulative _ G _ (𝓤 1) _ (𝓤 1)
      (@typ_λ nat cumulative _ G (𝓤 1) (var fzero) (𝓤 1) 0
       (@typ_𝓤 nat cumulative _ G 1 0 eq_refl) (typ_var fzero))
      (proj2 (product_spectrum G 1) (Nat.le_refl 1))).
Qed.

Lemma sealed_reduces {n} : @sealed n →ᵝ P.
Proof. exact (@step_beta nat n (𝓤 1) (var fzero) P). Qed.

Theorem binder_alternatives {n} (G : Ctx nat n) j :
  extended G (lam (𝓤 0) P) (Π (𝓤 0) (𝓤 j)) <-> 1 <= j.
Proof.
  split.
  - intros h. destruct (λ_inversion cumulative _ _ _ h) as [r [B [_ [p eq]]]].
    destruct (equiv_Π_inversion _ _ _ _ eq) as [_ cod].
    apply (proj1 (product_spectrum (G & 𝓤 0) j)).
    eapply typ_conv; [exact p | apply typ_𝓤 with (ℓ':=0); reflexivity | symmetry; exact cod].
  - intros hj. apply typ_λ with (ℓ:=0); [apply typ_𝓤; reflexivity |].
    apply product_spectrum. exact hj.
Qed.

Print Assumptions sealed_spectrum.
Print Assumptions binder_alternatives.

(** A fixed closed redex. Quantifying over every possible rank annotation on
    its head would make it unbounded, even though it contracts in one step. *)
Definition identity : Term nat 0 := lam (𝓤 0) (var fzero).
Theorem unbounded_chosen_head_rank d :
  extended ε (identity $ 𝓤 0) (𝓤 0) /\
  extended ε identity P /\ extended ε P (𝓤 (S d)) /\ d < S d.
Proof.
  assert (head : extended ε identity P).
  { apply typ_λ with (ℓ:=0); [apply typ_𝓤; reflexivity | exact (@typ_var nat cumulative _ (ε & 𝓤 0) fzero)]. }
  split.
  - exact (@typ_app nat cumulative _ ε _ (𝓤 0) _ (𝓤 0) head (@typ_𝓤 nat cumulative _ ε 0 0 eq_refl)).
  - repeat split; [exact head | apply product_spectrum; apply le_n_S, Nat.le_0_l | apply Nat.lt_succ_diag_r].
Qed.
Print Assumptions unbounded_chosen_head_rank.
