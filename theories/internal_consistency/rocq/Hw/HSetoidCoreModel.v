(** The actual rank core satisfies the relational form of the seven alternate
    EA-set axioms, given the displayed semantic laws of original-H models.
    Powersets are supplied as a total relation; this file does not choose a
    function from witnesses unique only up to the model's equality relation. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HSetSemantics HSetoidSemantics
  HSetoidFacts HSetoidSubstructure HSetoidSubstructureLaws HSetoidRankCore HSetoidFiniteRank.
Unset Implicit Arguments.

Definition hss_regular M a := forall b, hss_subset M b a ->
  (exists z, hs_membership M z b) -> exists z, hs_membership M z b /\
    forall w, hs_membership M w z -> ~ hs_membership M w b.

Record h_regularity_laws : Prop := {
  hrl_regularity : forall M, hs_model M -> forall a, hss_regular M a
}.

Theorem hss_model_regularity M (classic : h_classical)
    (regularity_laws : h_regularity_laws) : hs_model M -> forall a,
  (exists z, hs_membership M z a) -> exists z, hs_membership M z a /\
    forall w, hs_membership M w z -> ~ hs_membership M w a.
Proof.
  intros HM a Hnonempty.
  apply (hrl_regularity regularity_laws M HM a a);
    [apply hss_subset_refl|exact Hnonempty].
Qed.

Record hs_relational_easet_alt (M : h_setoid_structure) : Prop := {
  hs_alt_extensionality : forall a b, hs_equality M a b <->
    forall z, hs_membership M z a <-> hs_membership M z b;
  hs_alt_delta0_separation : forall a rho p, delta0b TH p = true ->
    exists y, forall z, hs_membership M z y <-> hs_membership M z a /\
      hs_formula_denote M (hs_extend M z rho) p;
  hs_alt_powerset_total : forall a, exists p, hss_pow M a p;
  hs_alt_hierarchy : forall a b, hs_membership M b (hs_hierarchy M a) <->
    exists z, hs_membership M z a /\ hss_subset M b (hs_hierarchy M z);
  hs_alt_regularity : forall a, (exists z, hs_membership M z a) ->
    exists z, hs_membership M z a /\ forall w, hs_membership M w z -> ~ hs_membership M w a;
  hs_alt_v_contains : forall a, hss_subset M a (hs_hierarchy M a);
  hs_alt_v_transitive : forall a, hss_transitive M (hs_hierarchy M a);
  hs_alt_successor_level : forall a, hss_empty M a \/ exists y p,
    hss_pow M y p /\ hs_equality M (hs_hierarchy M a) (hs_hierarchy M p)
}.

Definition hss_rank_core_structure M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (HM : hs_model M) anchor Hanchor :=
  hs_restrict M (hss_rank_core_substructure M classic rank_laws HM anchor Hanchor).

Theorem hss_rank_core_alt_axioms M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (induction_laws : h_finite_rank_induction_laws)
    (regularity_laws : h_regularity_laws)
    (HM : hs_model M) anchor Hanchor :
  hs_relational_easet_alt (hss_rank_core_structure M classic rank_laws HM anchor Hanchor).
Proof.
  unfold hss_rank_core_structure. constructor.
  - apply hs_restrict_extensionality; assumption.
  - apply hs_restrict_delta0_separation; [exact classic|exact HM|].
    intros a b. apply hss_rank_core_subset_closed; assumption.
  - intro a. destruct (hss_rank_core_pow_total M classic rank_laws HM (proj1_sig a)
      (proj2_sig a)) as [p [Hp Hpcore]].
    exists (exist _ p Hpcore). now apply hss_restrict_pow.
  - apply hs_restrict_hierarchy; assumption.
  - apply hss_restrict_regularity. apply hss_model_regularity; assumption.
  - apply hss_restrict_v_contains. apply hss_v_contains; assumption.
  - apply hss_restrict_v_transitive. apply hss_v_transitive; assumption.
  - intro a. destruct (hss_rank_core_successor_level M classic rank_laws induction_laws HM
      (proj1_sig a) (proj2_sig a)) as [Hempty|[y [p [Hy [Hp [Hpow Heq]]]]]].
    + left. now apply hss_restrict_empty.
    + right. exists (exist _ y Hy), (exist _ p Hp). split; [now apply hss_restrict_pow|exact Heq].
Qed.

Theorem hss_rank_core_equality_reflexive M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (HM : hs_model M) anchor Hanchor :
  forall x, hs_equality (hss_rank_core_structure M classic rank_laws HM anchor Hanchor) x x.
Proof. intro x. exact (hs_model_reflexive M HM (proj1_sig x)). Qed.

Theorem hss_rank_core_equality_euclidean M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (HM : hs_model M) anchor Hanchor :
  forall x y z, hs_equality (hss_rank_core_structure M classic rank_laws HM anchor Hanchor) x y ->
    hs_equality (hss_rank_core_structure M classic rank_laws HM anchor Hanchor) x z ->
    hs_equality (hss_rank_core_structure M classic rank_laws HM anchor Hanchor) y z.
Proof. intros x y z Hxy Hxz.
  exact (hs_model_euclidean M HM (proj1_sig x) (proj1_sig y) (proj1_sig z) Hxy Hxz). Qed.

Theorem hss_rank_core_membership_congruent M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (HM : hs_model M) anchor Hanchor :
  forall a b c d, hs_equality (hss_rank_core_structure M classic rank_laws HM anchor Hanchor) a b ->
    hs_equality (hss_rank_core_structure M classic rank_laws HM anchor Hanchor) c d ->
    (hs_membership (hss_rank_core_structure M classic rank_laws HM anchor Hanchor) a c <->
      hs_membership (hss_rank_core_structure M classic rank_laws HM anchor Hanchor) b d).
Proof. intros a b c d Hab Hcd.
  exact (hs_model_membership_congruent M classic HM
    (proj1_sig a) (proj1_sig b) (proj1_sig c) (proj1_sig d) Hab Hcd). Qed.

Theorem hss_rank_core_hierarchy_congruent M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (HM : hs_model M) anchor Hanchor :
  forall a b, hs_equality (hss_rank_core_structure M classic rank_laws HM anchor Hanchor) a b ->
    hs_equality (hss_rank_core_structure M classic rank_laws HM anchor Hanchor)
      (hs_hierarchy (hss_rank_core_structure M classic rank_laws HM anchor Hanchor) a)
      (hs_hierarchy (hss_rank_core_structure M classic rank_laws HM anchor Hanchor) b).
Proof. intros a b Hab.
  exact (hs_model_hierarchy_congruent M HM (proj1_sig a) (proj1_sig b) Hab). Qed.

Print Assumptions hss_model_regularity.
Print Assumptions hss_rank_core_alt_axioms.
Print Assumptions hss_rank_core_membership_congruent.
