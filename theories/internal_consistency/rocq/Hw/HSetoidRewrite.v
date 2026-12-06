(** Opt-in setoid rewriting for one explicitly supplied H model.  These
    facts are ordinary theorems; importing this file installs no global
    instances and does not ask typeclass search to construct a model. *)
From Stdlib Require Export Setoid Morphisms RelationClasses.
From Hw Require Import HSetSemantics HSetoidSemantics HSetoidFacts.
Unset Implicit Arguments.

Theorem hs_equality_equivalence M (HM : hs_model M) :
  Equivalence (hs_equality M).
Proof.
  constructor.
  - exact (hs_model_reflexive M HM).
  - exact (hs_model_symmetric M HM).
  - exact (hs_model_transitive M HM).
Qed.

Theorem hs_membership_morphism M (classic : h_classical) (HM : hs_model M) :
  Proper (hs_equality M ==> hs_equality M ==> iff) (hs_membership M).
Proof.
  intros a b E c d F. exact (hs_model_membership_congruent M classic HM a b c d E F).
Qed.

Theorem hs_hierarchy_morphism M (HM : hs_model M) :
  Proper (hs_equality M ==> hs_equality M) (hs_hierarchy M).
Proof. exact (hs_model_hierarchy_congruent M HM). Qed.

(** Local hypotheses are sufficient for the standard [setoid_rewrite],
    [reflexivity], [symmetry] and [transitivity] tactics. *)
Ltac hs_setoid M classic HM :=
  let E := fresh "Hhs_equivalence" in
  pose proof (hs_equality_equivalence M HM) as E;
  let P := fresh "Hhs_membership" in
  pose proof (hs_membership_morphism M classic HM) as P;
  let V := fresh "Hhs_hierarchy" in
  pose proof (hs_hierarchy_morphism M HM) as V.

Print Assumptions hs_equality_equivalence.
Print Assumptions hs_membership_morphism.
Print Assumptions hs_hierarchy_morphism.
