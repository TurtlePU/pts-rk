(** External coherence of the ORIGINAL annotated normal forms.  These laws
    transfer the useful computational projections of the combinatory normal
    model to Rocq without assuming equality of typing proofs.  They are NOT
    internal PTS inhabitants or resource-admission conditions.  No canonicity
    or Bottom-emptiness theorem is imported. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction DefEq Inversions
  Preservation Congruence AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy RedexRanks.

Module NormalFormCoherence.

Definition NormalizesTo {n} (t u : Term nat n) : Prop :=
  reduces_to nat n t u /\ normalb u = true.

Lemma reduction_equiv {n} (t u : Term nat n) :
  reduces_to nat n t u -> t =ᵝ u.
Proof.
  intro H; apply def_equiv_prop; exists u; split; [exact H|reflexivity].
Qed.

Lemma normal_path_identity {n} (u v : Term nat n) :
  normalb u = true -> reduces_to nat n u v -> u = v.
Proof.
  intros HN HR; inversion HR; subst; auto.
  exfalso; eapply normalb_sound; eassumption.
Qed.

Theorem normal_conversion_identity {n} (u v : Term nat n) :
  normalb u = true -> normalb v = true -> u =ᵝ v -> u = v.
Proof.
  intros Hu Hv H; apply def_equiv_prop in H as [w [Huw Hvw]].
  transitivity w; [eapply normal_path_identity|symmetry; eapply normal_path_identity];
    eassumption.
Qed.

Theorem normal_outputs_coherent {n} (t t' u u' : Term nat n) :
  t =ᵝ t' -> NormalizesTo t u -> NormalizesTo t' u' -> u = u'.
Proof.
  intros H [Hu Nu] [Hu' Nu']; apply normal_conversion_identity; try assumption.
  transitivity t; [symmetry; apply reduction_equiv; exact Hu|].
  transitivity t'; [exact H|apply reduction_equiv; exact Hu'].
Qed.

Theorem normal_product_components {n} (A A' : Term nat n) B B' :
  normalb A = true -> normalb B = true ->
  normalb A' = true -> normalb B' = true ->
  Π A B =ᵝ Π A' B' -> A = A' /\ B = B'.
Proof.
  intros NA NB NA' NB' HP; apply equiv_Π_inversion in HP as [HA HB].
  split; eapply normal_conversion_identity; eassumption.
Qed.

(** Both hidden ranks are recovered from original sorting uniqueness, NOT
    from the product's maximum rank.  No context well-formedness or choice
    of a particular sorting proof is required by this native statement. *)
Theorem ranked_normal_product_components {n} (G : Ctx nat n)
  (A A' : Term nat n) B B' a a' b b' :
  @typ nat RankSorts n G A (𝓤 a) ->
  @typ nat RankSorts n G A' (𝓤 a') ->
  @typ nat RankSorts (S n) (G & A) B (𝓤 b) ->
  @typ nat RankSorts (S n) (G & A') B' (𝓤 b') ->
  normalb A = true -> normalb B = true ->
  normalb A' = true -> normalb B' = true ->
  Π A B =ᵝ Π A' B' -> A = A' /\ B = B' /\ a = a' /\ b = b'.
Proof.
  intros HA HA' HB HB' NA NB NA' NB' HP.
  destruct (normal_product_components A A' B B' NA NB NA' NB' HP) as [EA EB].
  subst A' B'; repeat split; eapply sort_rank_unique; eassumption.
Qed.

Theorem normal_application_parameters_unique {n} (G : Ctx nat n)
  (f A A' : Term nat n) B B' a a' b b' :
  @typ nat RankSorts n G f (Π A B) ->
  @typ nat RankSorts n G f (Π A' B') ->
  @typ nat RankSorts n G A (𝓤 a) ->
  @typ nat RankSorts n G A' (𝓤 a') ->
  @typ nat RankSorts (S n) (G & A) B (𝓤 b) ->
  @typ nat RankSorts (S n) (G & A') B' (𝓤 b') ->
  normalb A = true -> normalb B = true ->
  normalb A' = true -> normalb B' = true ->
  A = A' /\ B = B' /\ a = a' /\ b = b'.
Proof.
  intros Hf Hf' HA HA' HB HB' NA NB NA' NB'.
  eapply ranked_normal_product_components; try eassumption.
  eapply uniqueness_of_typing; eassumption.
Qed.

(** Normalizing the result type does not require first choosing canonical
    product parameters.  Convertible original function types suffice. *)
Theorem application_type_conversion {n} (G : Ctx nat n)
  (f x A A' : Term nat n) B B' :
  @typ nat RankSorts n G f (Π A B) ->
  @typ nat RankSorts n G f (Π A' B') ->
  subst B x =ᵝ subst B' x.
Proof.
  intros Hf Hf'; assert (HP : Π A B =ᵝ Π A' B').
  { eapply uniqueness_of_typing; eassumption. }
  apply equiv_Π_inversion in HP as [_ HB].
  unfold subst; apply replace_equiv; exact HB.
Qed.

Theorem normalized_application_coherent {n} (G : Ctx nat n)
  (f x A A' u u' T T' : Term nat n) B B' :
  @typ nat RankSorts n G f (Π A B) ->
  @typ nat RankSorts n G f (Π A' B') ->
  NormalizesTo (app f x) u -> NormalizesTo (app f x) u' ->
  NormalizesTo (subst B x) T -> NormalizesTo (subst B' x) T' ->
  u = u' /\ T = T'.
Proof.
  intros Hf Hf' Hu Hu' HT HT'; split.
  - eapply normal_outputs_coherent; [reflexivity|exact Hu|exact Hu'].
  - eapply normal_outputs_coherent; [|exact HT|exact HT'].
    eapply application_type_conversion; eassumption.
Qed.

Theorem normalized_application_rank_coherent {n} (G : Ctx nat n)
  (f x A A' u u' T T' : Term nat n) B B' r r' :
  @typ nat RankSorts n G f (Π A B) ->
  @typ nat RankSorts n G f (Π A' B') ->
  NormalizesTo (app f x) u -> NormalizesTo (app f x) u' ->
  NormalizesTo (subst B x) T -> NormalizesTo (subst B' x) T' ->
  @typ nat RankSorts n G T (𝓤 r) ->
  @typ nat RankSorts n G T' (𝓤 r') ->
  u = u' /\ T = T' /\ r = r'.
Proof.
  intros Hf Hf' Hu Hu' HT HT' Hr Hr'.
  destruct (normalized_application_coherent G f x A A' u u' T T' B B'
    Hf Hf' Hu Hu' HT HT') as [Eu ET].
  subst u' T'; repeat split; eapply sort_rank_unique; eassumption.
Qed.

Theorem normalized_application_typed {n} (G : Ctx nat n)
  (f x A u T : Term nat n) B :
  @wf nat RankSorts n G ->
  @typ nat RankSorts n G f (Π A B) ->
  @typ nat RankSorts n G x A ->
  NormalizesTo (app f x) u -> NormalizesTo (subst B x) T ->
  @typ nat RankSorts n G u T.
Proof.
  intros HG Hf Hx [Hu _] [HT _].
  assert (Happ : @typ nat RankSorts n G (app f x) (subst B x)).
  { eapply typ_app; eassumption. }
  destruct (type_is_correct _ _ Happ HG) as [r Hr].
  eapply typ_conv with (T := subst B x) (ℓ := r).
  - eapply subject_reduction'; eassumption.
  - eapply subject_reduction'; eassumption.
  - apply reduction_equiv; exact HT.
Qed.

(** Independent choices may also start from convertible function/argument
    representatives.  No equality of application certificates is asserted. *)
Theorem normalized_application_congruence {n} (G : Ctx nat n)
  (f f' x x' A A' u u' T T' : Term nat n) B B' :
  @wf nat RankSorts n G ->
  @typ nat RankSorts n G f (Π A B) ->
  @typ nat RankSorts n G f' (Π A' B') ->
  f =ᵝ f' -> x =ᵝ x' ->
  NormalizesTo (app f x) u -> NormalizesTo (app f' x') u' ->
  NormalizesTo (subst B x) T -> NormalizesTo (subst B' x') T' ->
  u = u' /\ T = T'.
Proof.
  intros HG Hf Hf' Ef Ex Hu Hu' HT HT'; split.
  - eapply normal_outputs_coherent; [|exact Hu|exact Hu'].
    transitivity (app f' x); [apply app_cong_l|apply app_cong_r]; assumption.
  - assert (HP : Π A B =ᵝ Π A' B') by (eapply type_stability; eassumption).
    apply equiv_Π_inversion in HP as [_ EB].
    eapply normal_outputs_coherent; [|exact HT|exact HT'].
    transitivity (subst B' x).
    + unfold subst; apply replace_equiv; exact EB.
    + apply equiv_sub; exact Ex.
Qed.

(** Normalization before substitution is observationally irrelevant after
    the substituted result is normalized.  These statements concern literal
    computational projections, not equality of proof-bearing records. *)
Theorem normal_reindexing_coherent {m n} (sigma : Fin m -> Term nat n)
  (t u : Term nat m) (v w : Term nat n) :
  NormalizesTo t u -> NormalizesTo (replace sigma u) v ->
  NormalizesTo (replace sigma t) w -> v = w.
Proof.
  intros [Htu _] Hv Hw; eapply normal_outputs_coherent; [|exact Hv|exact Hw].
  apply replace_equiv; symmetry; apply reduction_equiv; exact Htu.
Qed.

Theorem normal_substitution_composition {l m n}
  (sigma : Fin l -> Term nat m) (tau : Fin m -> Term nat n)
  (t : Term nat l) (u : Term nat m) (v w : Term nat n) :
  NormalizesTo (replace sigma t) u ->
  NormalizesTo (replace tau u) v ->
  NormalizesTo (replace (fun i => replace tau (sigma i)) t) w -> v = w.
Proof.
  intros Hu Hv Hw; eapply normal_reindexing_coherent; [exact Hu|exact Hv|].
  rewrite replace_replace; exact Hw.
Qed.

(** A directly executable bounded attempt on the ordinary syntax.  Both
    budgets are explicit, and failure is retained.  This definition has no
    typing, normality or desired-equality premise. *)
Definition normalize_application {n} k l (f x : Term nat n) B :=
  (normalizeWithin k (app f x), normalizeWithin l (subst B x)).

Lemma normalize_within_output {n} k (t u : Term nat n) :
  normalizeWithin k t = Some u -> NormalizesTo t u.
Proof.
  unfold normalizeWithin; destruct (normalb (rounds k t)) eqn:HN;
    intro H; inversion H; subst; split; [apply rounds_sound|exact HN].
Qed.

Theorem normalize_application_success {n} k l (f x u T : Term nat n) B :
  normalize_application k l f x B = (Some u, Some T) ->
  NormalizesTo (app f x) u /\ NormalizesTo (subst B x) T.
Proof.
  unfold normalize_application; intro H; injection H as Hu HT.
  split; eapply normalize_within_output; eassumption.
Qed.

Theorem normalize_application_budget_independent {n} (G : Ctx nat n)
  k l k' l' (f x A A' u u' T T' : Term nat n) B B' :
  @typ nat RankSorts n G f (Π A B) ->
  @typ nat RankSorts n G f (Π A' B') ->
  normalize_application k l f x B = (Some u, Some T) ->
  normalize_application k' l' f x B' = (Some u', Some T') ->
  u = u' /\ T = T'.
Proof.
  intros Hf Hf' H H'.
  apply normalize_application_success in H as [Hu HT].
  apply normalize_application_success in H' as [Hu' HT'].
  exact (normalized_application_coherent G f x A A' u u' T T' B B'
    Hf Hf' Hu Hu' HT HT').
Qed.

Theorem normalize_application_success_typed {n} (G : Ctx nat n)
  k l (f x A u T : Term nat n) B :
  @wf nat RankSorts n G ->
  @typ nat RankSorts n G f (Π A B) ->
  @typ nat RankSorts n G x A ->
  normalize_application k l f x B = (Some u, Some T) ->
  @typ nat RankSorts n G u T.
Proof.
  intros HG Hf Hx H; apply normalize_application_success in H as [Hu HT].
  eapply normalized_application_typed; eassumption.
Qed.

End NormalFormCoherence.
