(** The exact low-rank boundary for inhabitation. Context entries in a
    rank-one telescope cannot serve as operators, even in the larger PTS. *)
From Stdlib Require Import PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Ranks.
From PTSrk.PTS Require Import SN.
From PTSrk.Cumulative Require Import Rules Heads Normalization Canonicity.

Definition flat {n} (G : Ctx nat n) :=
  forall i, Full.extended G (G !! i) (𝓤 0).

Lemma flat_cons {n} (G : Ctx nat n) A :
  flat G -> Full.extended G A (𝓤 0) -> flat (G & A).
Proof.
  intros h ha i. dependent elimination i as [fzero | fsucc i].
  - exact (@weakening nat _ G Full.cumulative A _ A ha).
  - exact (@weakening nat _ G Full.cumulative (G !! i) _ A (h i)).
Qed.

Lemma flat_no_operator {n} (G : Ctx nat n) A B :
  @wf nat Full.cumulative n G -> flat G ->
  (exists j, Π A B =ᵝ 𝓤 j) \/ (exists i, Π A B =ᵝ (G !! i)) -> False.
Proof.
  intros w low [[j e] | [i e]].
  - apply (sort_not_product j A B). symmetry; exact e.
  - destruct (Normalization.Unrestricted.View.product_view G A B 0 w
      (ex_intro _ (G !! i) (conj e (low i))))
      as [a [b [r [s [_ [_ [bad _]]]]]]]. lia.
Qed.

Lemma flat_atomic {n} (G : Ctx nat n) (w : @wf nat Full.cumulative n G)
    (low : flat G) t : Atomic t -> forall T, Full.extended G t T ->
    (exists j, T =ᵝ 𝓤 j) \/ (exists i, T =ᵝ (G !! i)).
Proof.
  induction 1; intros V ht.
  - destruct (𝓤_inversion Full.cumulative _ _ ht) as [j [_ e]]. left; eauto.
  - destruct (Π_inversion Full.cumulative _ _ _ ht) as [? [? [j [_ [_ [_ e]]]]]]. left; eauto.
  - right. exists i. exact (var_inversion Full.cumulative _ _ ht).
  - destruct (app_inversion Full.cumulative _ _ _ ht) as [A [B [hf _]]].
    exfalso. exact (flat_no_operator G A B w low (IHAtomic _ hf)).
Qed.

Lemma flat_variable {n} (G : Ctx nat n) (w : @wf nat Full.cumulative n G)
    (low : flat G) (x : Fin n) t :
  Full.extended G t (var x) -> exists i, var x =ᵝ (G !! i).
Proof.
  intro ht. destruct (head_result _ (Normalization.Unrestricted.main_lemma _ _ _ w ht))
    as [v [hv [atom | [A [b ->]]]]];
    pose proof (@subject_reduction' nat _ G Full.cumulative Full.cumulative_total
      _ _ _ ht w hv) as tv.
  - destruct (flat_atomic G w low v atom _ tv) as [[j e] | found].
    + exfalso. exact (variable_not_sort x j e).
    + exact found.
  - destruct (λ_inversion Full.cumulative _ _ _ tv) as [? [? [_ [_ e]]]].
    exfalso. exact (variable_not_product x _ _ e).
Qed.

(** At a product, apply the weakened proof to the fresh variable. *)
Lemma opened (sig : Sort_sig nat) {n} (G : Ctx nat n) A B t :
  @typ nat sig n G t (Π A B) ->
  @typ nat sig (S n) (G & A) (shift t $ var fzero) B.
Proof.
  intro h.
  pose proof (@typ_app nat sig _ (G & A) (shift t)
    (rename (weak fsucc) B) (var fzero) (shift A)
    (@weakening nat _ G sig _ _ A h) (typ_var fzero)) as body.
  assert (open_id : rename (weak fsucc) B ◁ var fzero = B).
  { unfold subst. rewrite replace_rename.
    transitivity (replace (fun i => var i) B); [| apply replace_var].
    apply replace_ext. intro x. dependent elimination x; reflexivity. }
  rewrite open_id in body. exact body.
Qed.

(** Every literal universe already has a closed original inhabitant. *)
Lemma nonempty_sort j : forall n (G : Ctx nat n), exists t, old G t (𝓤 j).
Proof.
  induction j; intros n G.
  - exists (𝓤 0). apply typ_𝓤; reflexivity.
  - destruct (IHj _ G) as [A ha]. exists (Π A (𝓤 0)).
    eapply typ_Π with (ℓₜ:=j) (ℓᵤ:=0);
      [exact ha | apply typ_𝓤; reflexivity | reflexivity].
Qed.

Section Reflection.
Variable sig : Sort_sig nat.
Variable total : @Sort_total_sig nat sig.
Variable include_old : forall n (G : Ctx nat n) t T, old G t T -> @typ nat sig n G t T.
Variable to_full : forall n (G : Ctx nat n) t T, @typ nat sig n G t T -> Full.extended G t T.
Variable ranks : forall a b c, @rule nat sig a b c -> a < c /\ b <= c.

Definition reflect_at n (T : Term nat n) :=
  forall G, @wf nat sig n G -> @wf nat Full.cumulative n G -> flat G ->
  forall k, k <= 1 -> @typ nat sig n G T (𝓤 k) ->
  forall t, Full.extended G t T -> exists v, @typ nat sig n G v T.

Lemma reflect_sn n (T : Term nat n) : SN T -> reflect_at n T.
Proof.
  intro h. apply sn_whr_snx with (P:=reflect_at) (P0:=reflect_at)
    (P1:=fun _ _ _ => True); try exact I; try assumption.
  - intros m j G w wf low k le _ _ _.
    destruct (nonempty_sort j _ G) as [v hv]. exists v. now apply include_old.
  - intros m A B _ _ _ ih G w wf low k le formed t ht.
    destruct (Π_inversion sig _ _ _ formed) as [a [b [c [r [ha [hb e]]]]]].
    apply equiv_𝓤_inversion in e. apply ranks in r.
    assert (a = 0) by lia. subst a. pose proof (to_full _ _ _ _ ha) as hA.
    destruct (ih (G & A) (wf_cons 0 w ha) (wf_cons 0 wf hA)
      (flat_cons _ _ low hA) b ltac:(lia) hb _ (opened Full.cumulative _ _ _ _ ht)) as [u hu].
    exists (lam A u). exact (@typ_λ nat sig _ G _ _ _ 0 ha hu).
  - intros m i G w wf low k le formed t ht.
    destruct (flat_variable G wf low i t ht) as [j e].
    exists (var j). eapply typ_conv; [apply typ_var | exact formed | symmetry; exact e].
  - intros m f u hf _ _ _ G w wf low k le formed t ht.
    destruct (app_inversion Full.cumulative _ _ _ (to_full _ _ _ _ formed))
      as [A [B [tf _]]]. exfalso.
    exact (flat_no_operator G A B wf low
      (flat_atomic G wf low f (strong_neutral_weakening _ hf) _ tf)).
  - intros m u _ ih. exact ih.
  - intros m A b _ _ _ _ G w wf low k le formed.
    destruct (λ_inversion sig _ _ _ formed) as [? [B [_ [_ e]]]].
    exfalso. exact (sort_not_product _ _ _ e).
  - intros m u v step _ _ ih G w wf low k le formed t ht.
    pose proof (reduction_weakening _ _ step) as uv.
    pose proof (@subject_reduction nat _ _ sig total _ _ _ formed w uv) as hv.
    destruct (ih G w wf low k le hv t
      (@typ_conv nat Full.cumulative m G t v u k ht
        (to_full _ _ _ _ hv) (eq_in _ _ _ uv))) as [x hx].
    exists x. eapply typ_conv; [exact hx | exact formed | symmetry; now apply eq_in].
  - intros. exact I.
  - intros. exact I.
Qed.

Theorem closed_reflection T k : k <= 1 -> @typ nat sig 0 ε T (𝓤 k) ->
  (exists t, Full.extended ε t T) <-> (exists t, @typ nat sig 0 ε t T).
Proof.
  intros le h. split.
  - intros [t ht]. assert (empty : flat ε) by (intro i; dependent elimination i).
    exact (reflect_sn 0 T (Normalization.Unrestricted.main_lemma
      _ _ _ wf_empty (to_full _ _ _ _ h)) ε wf_empty wf_empty empty k le h t ht).
  - intros [t ht]. exists t. now apply to_full.
Qed.
End Reflection.

Theorem low_cumulative T k : k <= 1 -> extended ε T (𝓤 k) ->
  (exists t, Full.extended ε t T) <-> (exists t, extended ε t T).
Proof.
  apply (closed_reflection cumulative cumulative_total (@embed) (@extend)).
  intros a b c. change (Nat.max (S a) b <= c -> a < c /\ b <= c). lia.
Qed.

Theorem low_original T k : k <= 1 -> old ε T (𝓤 k) ->
  (exists t, Full.extended ε t T) <-> (exists t, old ε t T).
Proof.
  apply (closed_reflection RankSorts RankSorts_total (fun _ _ _ _ h => h) (@Full.embed)).
  intros a b c. change (c = Nat.max (S a) b -> a < c /\ b <= c). lia.
Qed.

Print Assumptions low_cumulative.
Print Assumptions low_original.
