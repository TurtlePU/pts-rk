From Equations Require Import Equations.
From PTSrk.PTS Require Import Preservation SN.
Require Import PTSrk.Cumulative.Normalization PTSrk.Cumulative.Rules PTSrk.Cumulative.Heads.

Lemma var_reduct {n} (i : Fin n) (v : Term nat n) : var i ↠ᵝ v -> v = var i.
Proof. intro h. inversion h; subst; auto. inversion H. Qed.

Lemma variable_not_sort {n} (i : Fin n) j : ~ (@var nat n i =ᵝ 𝓤 j).
Proof.
  rewrite def_equiv_prop. intros [v [x y]]. apply var_reduct in x as ->.
  apply sort_reduct in y. discriminate.
Qed.

Lemma variable_not_product {n} (i : Fin n) (A : Term nat n) B :
  ~ (var i =ᵝ Π A B).
Proof. rewrite def_equiv_prop. intros [v [x y]]. apply var_reduct in x as ->.
  apply rtc_Π_repr in y as [? [? eq]]. discriminate.
Qed.

Module BySort (Law : SortLaw).
Module Norm := Normalization.BySort Law.
Import Norm Norm.View.Spec.
Local Existing Instance cumulative.
Local Existing Instance cumulative_total.

Lemma atomic_sort {n} (v : Term nat n) : Atomic v -> forall Γ T,
  (forall i, exists j, Γ !! i = 𝓤 j) ->
  extended Γ v T -> exists j, T =ᵝ 𝓤 j.
Proof.
  induction 1; intros Γ T' lookup h.
  - destruct (𝓤_inversion cumulative _ _ h) as [j [_ hu]]. eauto.
  - destruct (Π_inversion cumulative _ _ _ h) as [? [? [j [_ [_ [_ hu]]]]]]. eauto.
  - destruct (lookup i) as [j found]. exists j.
    rewrite <- found. exact (var_inversion cumulative _ _ h).
  - destruct (app_inversion cumulative _ _ _ h) as [A [B [hf _]]].
    destruct (IHAtomic Γ _ lookup hf) as [j hj].
    exfalso. apply (sort_not_product j A B). symmetry; exact hj.
Qed.

Definition bottom j : Term nat 0 := Π (𝓤 j) (var fzero).
Theorem bottom_empty j t : ~ extended ε t (bottom j).
Proof.
  intros ht. pose (Γ := ε & @𝓤 nat 0 j).
  pose proof (@weakening nat _ _ cumulative _ _ (𝓤 j) ht) as weak.
  pose proof (@typ_app nat cumulative _ Γ _ (var fzero) _ (𝓤 j)
              weak (@typ_var nat cumulative _ Γ fzero)) as body.
  assert (w : wf Γ) by (eapply wf_cons with (ℓ:=0); [constructor | apply typ_𝓤; apply Law.ground]).
  destruct (head_result _ (main_lemma _ _ _ w body)) as [v [hv shape]].
  pose proof (@subject_reduction' nat _ Γ cumulative cumulative_total _ _ _ body w hv) as tv.
  destruct shape as [atom | [A [b ->]]].
  - assert (lookup : forall i, exists k, Γ !! i = 𝓤 k).
    { intros i. dependent elimination i as [fzero | fsucc i]; [exists j; reflexivity | dependent elimination i]. }
    destruct (atomic_sort _ atom Γ _ lookup tv) as [k hk].
    exact (variable_not_sort fzero k hk).
  - destruct (λ_inversion cumulative _ _ _ tv) as [? [? [_ [_ e]]]].
    exact (variable_not_product fzero _ _ e).
Qed.
End BySort.

Include BySort GroundOnly.
Module Unrestricted := BySort AllSorts.

Print Assumptions bottom_empty.
