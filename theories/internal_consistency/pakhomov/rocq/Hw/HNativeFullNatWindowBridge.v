(** A bounded native addition row enters the literal full-NAT graph through
    its seed.  Conversely, FullNat's reconstruction theorem recovers a row in
    every suitable chosen window. *)
From Hw Require Import HSetSemantics HSetoidSemantics HSetoidFacts HFullNatGraphs
  HNativeFullNatSyntax HNativeFullNat HNativeBoundedGraphs HNativeAddition
  HNativeAdditionLaws HNativeAdditionSeed HNativeAdditionSyntax.
Unset Implicit Arguments.

Theorem hnf_add_lift_monotone M
    (p q : hs_carrier M -> hs_carrier M -> hs_carrier M -> Prop) :
  (forall a b c, p a b c -> q a b c) -> forall a b c,
  hns_add_lift M p a b c -> hns_add_lift M q a b c.
Proof.
  intros H a b c [Ha [Hb [Hc [Hz|[n [r [Hnb [Hrc Hr]]]]]]]].
  - split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|]. now left.
  - split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|].
    right. exists n,r. split; [exact Hnb|]. split; [exact Hrc|]. now apply H.
Qed.

Theorem hnf_add_stage_increasing M (classic : h_classical) (HM : hs_model M) n :
  forall a b c, hnf_add_stage M n a b c -> hnf_add_stage M (S n) a b c.
Proof.
  induction n as [|n IH]; intros a b c H.
  - apply (proj2 (hnf_add_stage_lift M classic HM 0 a b c)).
    apply (proj2 (hnf_add_lift_congr M _ (hna_seed M)
      (hnf_add_seed_denote M classic HM) a b c)).
    apply (hna_seed_up M classic HM a b c), (proj1 (hnf_add_seed_denote M classic HM a b c)), H.
  - apply (proj2 (hnf_add_stage_lift M classic HM (S n) a b c)).
    apply (hnf_add_lift_monotone M _ _ IH a b c).
    exact (proj1 (hnf_add_stage_lift M classic HM n a b c) H).
Qed.

Theorem hnf_add_seed_in_stage M (classic : h_classical) (HM : hs_model M) n a b c :
  hnf_add_stage M 0 a b c -> hnf_add_stage M n a b c.
Proof.
  intro H. induction n as [|n IH]; [exact H|].
  exact (hnf_add_stage_increasing M classic HM n a b c IH).
Qed.

Theorem hnf_add_of_window M (classic : h_classical) (HM : hs_model M) d h a b c :
  hss_rank_margin M 4 d -> hna_spec M d h -> hss_nat M a -> hss_nat M b ->
  hnb_rel M h a b c -> hfg_add M a b c.
Proof.
  intros Hmargin Hspec Ha Hb Hr.
  apply (proj2 (hnf_add_stage5 M a b c)), (hnf_add_seed_in_stage M classic HM 5 a b c).
  apply (proj2 (hnf_add_seed_denote M classic HM a b c)).
  split; [exact Ha|]. split; [exact Hb|]. split.
  - exact (hna_spec_nat_output M classic HM d h a Hspec Ha b c Hb Hr).
  - exists d. split; [exact (proj1 Hspec)|]. split; [exact Hmargin|]. exists h. auto.
Qed.

Print Assumptions hnf_add_stage_increasing.
Print Assumptions hnf_add_of_window.
