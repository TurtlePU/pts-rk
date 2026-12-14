(** Re-state the two relations and the claims over the actual annotated
    syntax. In particular no rule lifts an arbitrary variable. *)
From Stdlib Require Import PeanoNat Lia.
From PTSrk Require Import Ranks.
From PTSrk.PTS Require Import Preservation SN.
From PTSrk.Cumulative Require Import Rules.
From PTSrk.Cumulative Require Audit Low RankTest Spectrum Scan Rounds.

Definition full : Sort_sig nat :=
  {| axiom := fun _ _ => True;
     rule := fun a b c => Nat.max (S a) b <= c |}.

Definition embeds {n} (G : Ctx nat n) t T :
  @typ nat Audit.raised n G t T -> @typ nat full n G t T := extend G t T.

Definition normalization {n} (G : Ctx nat n) t T :
  @wf nat full n G -> @typ nat full n G t T -> @sn nat n t :=
  Normalization.Unrestricted.strong_normalization G t T.

Definition consistency j t : ~ @typ nat full 0 ε t (Π (𝓤 j) (var fzero)) :=
  Canonicity.Unrestricted.bottom_empty j t.

Definition provable (s : Sort_sig nat) C := exists t, @typ nat s 0 ε t C.

Definition conservative C k : k <= 1 ->
  @typ nat Audit.raised 0 ε C (𝓤 k) ->
  (provable full C <-> provable Audit.raised C) := Low.low_cumulative C k.

Definition original C k : k <= 1 ->
  @typ nat RankSorts 0 ε C (𝓤 k) ->
  (provable full C <-> provable RankSorts C) := Low.low_original C k.

Theorem sharp i r :
  @typ nat RankSorts 0 ε (RankTest.test i r) (𝓤 2) /\
  @typ nat full 0 ε (RankTest.proof i r) (RankTest.test i r) /\
  ~ provable Audit.raised (RankTest.test i r) /\
  forall k, @typ nat Audit.raised 0 ε (RankTest.test i r) (𝓤 k) -> 2 <= k.
Proof.
  destruct (RankTest.strict i r) as [formed [hit miss]].
  split; [exact formed |]. split; [exact hit |]. split; [exact miss |].
  intros k hk. destruct (Nat.le_gt_cases 2 k) as [le | low]; [exact le |].
  exfalso. apply miss. apply (proj1 (conservative _ k ltac:(lia) hk)). now exists (RankTest.proof i r).
Qed.

Definition classifier {n} (t : Term nat n) G T :
  @wf nat full n G -> @typ nat full n G t T -> Spectrum.family_of full G t :=
  Spectrum.all_sorts t G T.

Theorem rigid_application i j k :
  @typ nat full 0 ε (lam (𝓤 j) (var fzero) $ 𝓤 i) (𝓤 k) <-> k = j.
Proof.
  split.
  - intro h. destruct (app_inversion full _ _ _ h) as [A [B [op [_ e]]]].
    destruct (λ_inversion full _ _ _ op) as [r [T [_ [body eq]]]].
    destruct (equiv_Π_inversion _ _ _ _ eq) as [_ bc].
    assert (same : B =ᵝ 𝓤 j).
    { transitivity T; [exact bc | exact (var_inversion full _ _ body)]. }
    apply (@equiv_𝓤_inversion nat 0 k j). etransitivity; [exact e |].
    exact (replace_equiv _ _ _ same).
  - intros ->. exact (@typ_app nat full _ ε _ (𝓤 j) _ (𝓤 j)
      (@typ_λ nat full _ ε (𝓤 j) (var fzero) (𝓤 j) 0
       (@typ_𝓤 nat full _ ε j 0 I) (typ_var fzero)) (@typ_𝓤 nat full _ ε i j I)).
Qed.

Print Assumptions embeds.
Print Assumptions normalization.
Print Assumptions consistency.
Print Assumptions conservative.
Print Assumptions original.
Print Assumptions sharp.
Print Assumptions classifier.
Print Assumptions rigid_application.

(** Computation at equal or increasing ranks reflects all the way to
    PTSrk, allowing different programs for the same numerical function. *)
Theorem classification j h : Audit.represented full j j h <-> Audit.polynomial h.
Proof.
  split.
  - intros [t [typed runs]].
    destruct (Polynomial.Unrestricted.polynomial_bound j j t h (Nat.le_refl j) typed runs)
      as [p hp]. exists p. intros m pos. specialize (hp m (or_introl pos)).
    unfold Counts.clock in hp. now rewrite Nat.eqb_refl in hp.
  - intro poly. destruct (proj2 (proj2 (Audit.classification j h)) poly) as [t [ht runs]].
    exists t. exact (conj (Full.embed _ _ _ ht) runs).
Qed.

Theorem rank_gain i j h : i < j ->
  Audit.represented full i j h -> forall m, h m = h 0.
Proof.
  intros lt [t [typed runs]].
  destruct (Polynomial.Unrestricted.polynomial_bound i j t h (Nat.lt_le_incl _ _ lt) typed runs)
    as [p hp]. intro m. rewrite (hp m (or_intror lt)), (hp 0 (or_intror lt)).
  unfold Counts.clock. rewrite (proj2 (Nat.eqb_neq i j) ltac:(lia)). reflexivity.
Qed.

Theorem numerical_reflection i j h : i <= j ->
  (Audit.represented full i j h <-> Audit.represented RankSorts i j h).
Proof.
  intro le. split; [|intros [t [ht runs]]; exists t; exact (conj (Full.embed _ _ _ ht) runs)].
  intro rep. destruct (Nat.eq_dec i j) as [-> | ne].
  - exact (proj2 (proj2 (Audit.classification j h)) (proj1 (classification j h) rep)).
  - pose proof (rank_gain i j h ltac:(lia) rep) as fixed.
    exists (lam (Audit.church i) (ChurchIteration.literal j (h 0))). split.
    + eapply typ_λ; [apply ChurchIteration.numeral_formed | apply ChurchIteration.literal_typed].
    + intro m. rewrite (fixed m). transitivity
        (@ChurchIteration.literal 1 j (h 0) ◁ ChurchIteration.literal i m).
      * apply eq_in, step_beta.
      * unfold ChurchIteration.literal. cbn [subst replace].
        rewrite ChurchIteration.replace_times. reflexivity.
Qed.

Theorem lower_bounds i j :
  (Audit.represented full i j (fun n => n mod 2) -> j < i) /\
  (Audit.represented full i j (fun n => n / 2) -> j < i) /\
  (Audit.represented full i j (fun n => Nat.log2_up (S n)) -> j < i).
Proof.
  destruct (RankLimits.original_limits i j) as [p [q b]].
  repeat split; intro rep; destruct (Nat.le_gt_cases i j) as [le | lt]; try assumption.
  - apply p. exact (proj1 (numerical_reflection i j _ le) rep).
  - apply q. exact (proj1 (numerical_reflection i j _ le) rep).
  - apply b. exact (proj1 (numerical_reflection i j _ le) rep).
Qed.

Print Assumptions classification.
Print Assumptions rank_gain.
Print Assumptions numerical_reflection.
Print Assumptions lower_bounds.

From PTSrk.NormalizationComplexity Require Import Bounds AutomaticBound Runtime.
From PTSrk.NormalizationComplexity Require Normalization.

Definition scan_bound (t T : Term nat 0) : @typ nat full 0 ε t T ->
    Redexes.bounded ε t (fst (conservativeRankCosted t)) /\
    fst (conservativeRankCosted t) <= 2 * encodingSize t + 1 /\
    snd (conservativeRankCosted t) <= 7 * encodingSize t.
Proof.
  intro h. rewrite conservativeRankCosted_correct.
  split; [exact (Scan.scan t _ _ _ _ wf_empty I I (Nat.le_refl _) (Nat.le_refl _) h) |].
  split; [apply conservative_rank_magnitude | apply conservative_rank_linear_cost].
Qed.

Definition fixed {n} d G (t T : Term nat n) :
  @wf nat full n G -> @typ nat full n G t T -> Redexes.bounded G t d ->
  exists u, fst (normalizeCosted d t) = Some u /\ t ↠ᵝ u /\
    (forall v, ~ u →ᵝ v) /\ @typ nat full n G u T /\
    snd (normalizeCosted d t) <= tower (2*d+1) (nodes t+5*d+2) :=
  Rounds.fixed_degree d G t T.

Definition auto_bound (t T : Term nat 0) : @typ nat full 0 ε t T ->
  exists u, fst (Normalization.automaticNormalizer t) = Some u /\ t ↠ᵝ u /\
    (forall v, ~ u →ᵝ v) /\ @typ nat full 0 ε u T /\
    snd (Normalization.automaticNormalizer t) <= tower (4*encodingSize t+3) (18*encodingSize t+8) :=
  Scan.automatic t T.

Theorem auto_product_only (t T : Term nat 0) : @typ nat Audit.raised 0 ε t T ->
  exists u, fst (Normalization.automaticNormalizer t) = Some u /\ t ↠ᵝ u /\
    (forall v, ~ u →ᵝ v) /\ @typ nat Audit.raised 0 ε u T /\
    snd (Normalization.automaticNormalizer t) <= tower (4*encodingSize t+3) (18*encodingSize t+8).
Proof.
  intro h. destruct (auto_bound _ _ (embeds _ _ _ h)) as [u [out [path [nf [_ cost]]]]].
  exists u. split; [exact out |]. split; [exact path |]. split; [exact nf |].
  split; [|exact cost]. exact (@subject_reduction' nat _ _ cumulative cumulative_total
    _ _ _ h wf_empty path).
Qed.

Print Assumptions auto_product_only.
Print Assumptions scan_bound.
Print Assumptions fixed.
Print Assumptions auto_bound.
