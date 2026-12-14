(** Concrete semantic suppliers for the internal H model constructions.
    These native proofs never invoke completeness or reconstruct certificates.
    Classical logic is explicit, and finite-rank induction uses its displayed
    H formula rather than an arbitrary carrier predicate. *)
From Hw Require Import HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HSetoidFiniteRank HSetoidCoreModel HSetoidCardinalSets HNativeHierarchy HNativeOrdinals.
Unset Implicit Arguments.

Theorem hn_rank_core_laws (classic : h_classical) : h_rank_core_laws.
Proof.
  constructor; intros M HM.
  - exact (hn_v_transitive M classic HM).
  - exact (hn_v_contains M classic HM).
  - exact (hn_v_member M classic HM).
  - exact (hn_v_hierarchy_closed M classic HM).
Qed.

Theorem hn_regularity_laws (classic : h_classical) : h_regularity_laws.
Proof. constructor. intros M HM. exact (hn_regularity M classic HM). Qed.

Theorem hn_ordinal_trichotomy_laws (classic : h_classical) : h_ordinal_trichotomy_laws.
Proof. constructor. intros M HM. exact (hn_ordinal_trichotomy M classic HM). Qed.

Theorem hn_finite_rank_induction_laws (classic : h_classical) : h_finite_rank_induction_laws.
Proof.
  constructor. intros M HM Hbase Hstep. apply (hn_nat_definable_induction M classic HM).
  - exists h_finite_rank_template, (fun _ => hs_default M).
    split; [exact h_finite_rank_template_language|].
    intro a. apply hss_finite_rank_template_denote. exact classic.
  - intros a _ Ha. now apply Hbase.
  - intros a b Ha _ Hab Hpa. exact (Hstep a b Ha Hab Hpa).
Qed.

Theorem hn_natural_finite_rank M (classic : h_classical) (HM : hs_model M) delta :
  hss_nat M delta -> hss_finite_rank_property M delta.
Proof.
  exact (hss_natural_finite_rank M classic (hn_rank_core_laws classic)
    (hn_finite_rank_induction_laws classic) HM delta).
Qed.

Print Assumptions hn_rank_core_laws.
Print Assumptions hn_regularity_laws.
Print Assumptions hn_ordinal_trichotomy_laws.
Print Assumptions hn_finite_rank_induction_laws.
Print Assumptions hn_natural_finite_rank.
