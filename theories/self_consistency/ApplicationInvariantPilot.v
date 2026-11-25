(** Concrete boundaries for the source invariant's application case.
    These are native theorems about ORIGINAL annotated PTS terms and typing.
    They refute specific weakened invariants, not fixed-rank coded finite
    semantics, internal normalization, or bounded soundness in general. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction Preservation
  AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import InvariantObstructions NormalFormCoherence.

Module ApplicationInvariantPilot.
Module IO := InvariantObstructions.InvariantObstructions.
Module NF := NormalFormCoherence.NormalFormCoherence.

Definition Normal {n} (t : Term nat n) := forall u, ~ step nat n t u.
Definition sort_head {n} (t : Term nat n) : bool :=
  match t with 𝓤 _ => true | _ => false end.
Definition universe : Term nat 0 := 𝓤 0.
Definition variable : Term nat 1 := var fzero.
Definition identity : Term nat 0 := lam universe variable.
Definition identity_application : Term nat 0 := app identity universe.

Theorem universe_typed : @typ nat RankSorts 0 ε universe (𝓤 0).
Proof. constructor; reflexivity. Qed.
Theorem variable_typed : @typ nat RankSorts 1 (ε & universe) variable (𝓤 0).
Proof. change (typ (ε & universe) variable ((ε & universe) !! fzero)); constructor. Qed.
Theorem variable_substitution : subst variable universe = universe.
Proof. reflexivity. Qed.
Theorem variable_substitution_typed :
  @typ nat RankSorts 0 ε (subst variable universe) (subst (𝓤 0) universe).
Proof. apply substitution_lemma with (U:=universe); [apply variable_typed|apply universe_typed]. Qed.
Theorem substitution_head_changes :
  sort_head variable = false /\ sort_head (subst variable universe) = true.
Proof. split; reflexivity. Qed.

Theorem identity_typed : @typ nat RankSorts 0 ε identity (Π universe (𝓤 0)).
Proof. apply typ_λ with (ℓ:=0); [apply universe_typed|apply variable_typed]. Qed.
Theorem identity_application_typed :
  @typ nat RankSorts 0 ε identity_application (𝓤 0).
Proof.
  change (typ ε identity_application (subst (𝓤 0) universe)).
  apply typ_app with (U:=universe); [apply identity_typed|apply universe_typed].
Qed.
Theorem identity_application_step : step nat 0 identity_application universe.
Proof. change (step nat 0 (app (lam universe variable) universe) (subst variable universe)); constructor. Qed.
Theorem typed_beta_head_changes :
  @typ nat RankSorts 0 ε identity_application (𝓤 0) /\
  @typ nat RankSorts 0 ε universe (𝓤 0) /\
  step nat 0 identity_application universe /\
  sort_head identity_application = false /\ sort_head universe = true.
Proof. repeat split; try reflexivity; auto using identity_application_typed, universe_typed, identity_application_step. Qed.

(** Normal children alone do not supply the application invariant.  Delta
    is deliberately not claimed typable.  Prove absence of ANY normal
    reduct, rather than merely existence of one infinite reduction path. *)
Definition delta := IO.delta.
Definition omega := IO.omega.
Theorem delta_normalb : normalb delta = true.
Proof. reflexivity. Qed.
Theorem delta_normal : Normal delta.
Proof. exact (normalb_sound delta delta_normalb). Qed.
Theorem omega_step_identity u : step nat 0 omega u -> u = omega.
Proof.
  intro H; unfold omega, IO.omega in H; inversion H; subst.
  - exfalso; eapply delta_normal; eassumption.
  - exfalso; eapply delta_normal; eassumption.
  - reflexivity.
Qed.
Theorem omega_reduction_identity u : reduces_to nat 0 omega u -> u = omega.
Proof.
  intro H; remember omega as start eqn:E in H.
  induction H; [exact E|].
  apply IHRTC; subst x; now apply omega_step_identity in H.
Qed.
Theorem omega_no_normal_reduct u : reduces_to nat 0 omega u -> ~ Normal u.
Proof.
  intro H; apply omega_reduction_identity in H; subst u.
  intro HN; apply (HN omega), IO.omega_beta_loop.
Qed.
Theorem omega_no_normalizes u : ~ NF.NormalizesTo omega u.
Proof.
  intros [HR HN]; eapply omega_no_normal_reduct; [exact HR|].
  exact (normalb_sound u HN).
Qed.
Theorem normal_children_not_normalizing_application :
  Normal delta /\ Normal delta /\
  ~ exists u, NF.NormalizesTo (app delta delta) u.
Proof.
  split; [apply delta_normal|split; [apply delta_normal|]].
  intros [u H]; exact (omega_no_normalizes u H).
Qed.

(** A literal reducibility product clause over the raw rank-two carrier.
    P and Q are independent semantic fibers in the context of its argument.
    This computes ORIGINAL product ranks, not a meta-level surrogate rule. *)
Definition product_clause {n} (C : Term nat n) (P Q : Term nat (S n)) :=
  Π C (Π P (shift Q)).

Theorem product_clause_sorted {n} (G : Ctx nat n) C P Q a b :
  @typ nat RankSorts n G C (𝓤 2) ->
  @typ nat RankSorts (S n) (G & C) P (𝓤 a) ->
  @typ nat RankSorts (S n) (G & C) Q (𝓤 b) ->
  @typ nat RankSorts n G (product_clause C P Q)
    (𝓤 (Nat.max 3 (Nat.max (S a) b))).
Proof.
  intros HC HP HQ; unfold product_clause.
  eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=Nat.max (S a) b); [exact HC| |reflexivity].
  exact (IO.implication_sorted (G & C) P Q a b HP HQ).
Qed.

Theorem product_clause_not_same_fiber {n} (G : Ctx nat n) C P Q r :
  @typ nat RankSorts n G C (𝓤 2) ->
  @typ nat RankSorts (S n) (G & C) P (𝓤 r) ->
  @typ nat RankSorts (S n) (G & C) Q (𝓤 r) ->
  ~ @typ nat RankSorts n G (product_clause C P Q) (𝓤 r).
Proof.
  intros HC HP HQ Hbad.
  pose proof (IO.sort_unique G _ _ _ (product_clause_sorted G C P Q r r HC HP HQ) Hbad) as E.
  pose proof (Nat.le_max_l (S r) r).
  pose proof (Nat.le_max_r 3 (Nat.max (S r) r)); lia.
Qed.

Fixpoint arrow_rank (r k : nat) : nat :=
  match k with 0 => r | S j => Nat.max 3 (S (arrow_rank r j)) end.
Fixpoint iterated_product {n} (C P : Term nat n) (k : nat) : Term nat n :=
  match k with 0 => P | S j =>
    product_clause C (shift (iterated_product C P j)) (shift (iterated_product C P j))
  end.

Theorem iterated_product_sorted {n} (G : Ctx nat n) C P r k :
  @typ nat RankSorts n G C (𝓤 2) ->
  @typ nat RankSorts n G P (𝓤 r) ->
  @typ nat RankSorts n G (iterated_product C P k) (𝓤 (arrow_rank r k)).
Proof.
  intros HC HP; induction k; cbn [iterated_product arrow_rank]; [exact HP|].
  pose proof (weakening RankSorts _ _ C IHk) as HS.
  pose proof (product_clause_sorted G C _ _ _ _ HC HS HS) as H.
  replace (Nat.max (S (arrow_rank r k)) (arrow_rank r k)) with (S (arrow_rank r k)) in H by lia.
  exact H.
Qed.
Theorem arrow_rank_growth r k : r+k <= arrow_rank r k.
Proof. induction k; cbn [arrow_rank]; [lia|pose proof (Nat.le_max_r 3 (S (arrow_rank r k))); lia]. Qed.
Theorem iterated_product_exceeds_rank {n} (G : Ctx nat n) C P r bound :
  @typ nat RankSorts n G C (𝓤 2) ->
  @typ nat RankSorts n G P (𝓤 r) ->
  ~ @typ nat RankSorts n G (iterated_product C P (S bound)) (𝓤 bound).
Proof.
  intros HC HP Hbad.
  pose proof (IO.sort_unique G _ _ _ (iterated_product_sorted G C P r (S bound) HC HP) Hbad).
  pose proof (arrow_rank_growth r (S bound)); lia.
Qed.

(** Ordinary double negation does not erase this rank increase.  This is
    only the literal encoding (P -> Bottom) -> Bottom and a product clause
    with that codomain; defunctionalized or other continuation encodings
    are not ruled out. *)
Definition bottom {n} : Term nat n := Π (𝓤 0) (var fzero).
Definition negation {n} (P : Term nat n) := IO.implication P bottom.
Definition double_negation {n} (P : Term nat n) := negation (negation P).

Theorem bottom_sorted {n} (G : Ctx nat n) :
  @typ nat RankSorts n G bottom (𝓤 1).
Proof.
  unfold bottom; eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=0).
  - constructor; reflexivity.
  - change (typ (G & 𝓤 0) (var fzero) ((G & 𝓤 0) !! fzero)); constructor.
  - reflexivity.
Qed.
Theorem negation_sorted {n} (G : Ctx nat n) P r :
  @typ nat RankSorts n G P (𝓤 r) ->
  @typ nat RankSorts n G (negation P) (𝓤 (S r)).
Proof.
  intro HP; pose proof (IO.implication_sorted G P bottom r 1 HP (bottom_sorted G)) as H.
  replace (Nat.max (S r) 1) with (S r) in H by lia; exact H.
Qed.
Theorem double_negation_sorted {n} (G : Ctx nat n) P r :
  @typ nat RankSorts n G P (𝓤 r) ->
  @typ nat RankSorts n G (double_negation P) (𝓤 (S (S r))).
Proof. intro HP; apply negation_sorted, negation_sorted, HP. Qed.
Theorem cps_product_clause_sorted {n} (G : Ctx nat n) C P Q a b :
  @typ nat RankSorts n G C (𝓤 2) ->
  @typ nat RankSorts (S n) (G & C) P (𝓤 a) ->
  @typ nat RankSorts (S n) (G & C) Q (𝓤 b) ->
  @typ nat RankSorts n G (product_clause C P (double_negation Q))
    (𝓤 (Nat.max 3 (Nat.max (S a) (S (S b))))).
Proof. intros HC HP HQ; apply product_clause_sorted; auto using double_negation_sorted. Qed.
Theorem cps_product_clause_not_same_fiber {n} (G : Ctx nat n) C P Q r :
  @typ nat RankSorts n G C (𝓤 2) ->
  @typ nat RankSorts (S n) (G & C) P (𝓤 r) ->
  @typ nat RankSorts (S n) (G & C) Q (𝓤 r) ->
  ~ @typ nat RankSorts n G (product_clause C P (double_negation Q)) (𝓤 r).
Proof.
  intros HC HP HQ Hbad.
  pose proof (IO.sort_unique G _ _ _ (cps_product_clause_sorted G C P Q r r HC HP HQ) Hbad).
  pose proof (Nat.le_max_r (S r) (S (S r))).
  pose proof (Nat.le_max_r 3 (Nat.max (S r) (S (S r)))); lia.
Qed.

End ApplicationInvariantPilot.
