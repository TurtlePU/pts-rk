(** The literal full-NAT multiplication graph stabilizes after its five
    extension stages.  At an interior output, both predecessor graphs are
    recovered in one native bounded window. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidScopedSemantics HFullNatGraphs
  HNativeHierarchy HNativeOrdinals HNativeBoundedGraphs HNativeAddition
  HNativeAdditionLaws HNativeAdditionSeed HNativeFullNatSyntax HNativeFullNat
  HNativeArithmeticWindows HNativeArithmeticDenotation HNativeFullNatWindowBridge.
Import ListNotations.
Unset Implicit Arguments.

Definition hnm_seed M a b c :=
  hss_nat M a /\ hss_nat M b /\ hss_nat M c /\
    ((hss_empty M c /\ (hss_empty M a \/ hss_empty M b)) \/
      hnw_mul_interior M a b c).

Theorem hnm_seed_denote M (classic : h_classical) (HM : hs_model M) a b c :
  hnf_mul_stage M 0 a b c <-> hnm_seed M a b c.
Proof.
  unfold hnf_mul_stage, hs_template_denote.
  change (hs_formula_denote M (hs_slots M [a;b;c]) hns_mul_seed_template <->
    hnm_seed M a b c).
  rewrite (hnas_mul_seed_denote M classic HM). reflexivity.
Qed.

Theorem hnm_seed_right_bound M (classic : h_classical) (HM : hs_model M) a b c :
  hnm_seed M a b c -> ~ hss_empty M a -> hss_subset M b c.
Proof.
  intros [_ [_ [_ [[_ [Ha|Hb]]|[d [_ [_ [h [f [Hspec Hrow]]]]]]]]]] Hnon.
  - exfalso. exact (Hnon Ha).
  - intros x Hx. exfalso. exact (Hb x Hx).
  - exact (hnw_mul_right_bound M classic HM d h f Hspec a b c Hrow Hnon).
Qed.

Theorem hnm_seed_nonzero_in_graph M (classic : h_classical) (HM : hs_model M)
    d h f a b c :
  hnw_mul_spec M d h f -> hnm_seed M a b c -> ~ hss_empty M a ->
  hs_membership M a d -> hs_membership M b d -> hs_membership M c d ->
  hnb_rel M f a b c.
Proof.
  intros Hspec [_ [_ [_ [[Hc [Ha|Hb]]|Hinter]]]] Hnon Had Hbd Hcd.
  - exfalso. exact (Hnon Ha).
  - apply (proj2 (hnw_mul_zero_iff M classic HM d h f a b c Hspec Hb)). auto.
  - exact (hnw_mul_interior_in_graph M classic HM d h f a b c
      Hspec Hinter Had Hbd Hcd).
Qed.

Theorem hnm_seed_up M (classic : h_classical) (HM : hs_model M) a b c :
  hnm_seed M a b c -> hns_mul_lift M (hnm_seed M) a b c.
Proof.
  intros [Ha [Hb [Hc [Hz|[d [Hd [Hmargin [h [f [Hspec Hrow]]]]]]]]]].
  - split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|]. now left.
  - split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|].
    assert (Hcases : hss_empty M a \/ ~ hss_empty M a) by (apply classic; tauto).
    destruct Hcases as [Ha0|Hnon].
    + left. split; [|now left].
      exact (hnw_mul_left_zero M classic HM d h f Hspec a b c Hrow Ha0).
    + destruct (proj2 Hb b (or_intror (hs_model_reflexive M HM b))) as [[n [_ Hnb]]|Hb0].
      * pose proof (hss_nat_member M classic HM b n Hb
          (hss_successor_member M HM n b Hnb)) as Hn.
        destruct (proj1 (hnw_mul_successor_iff M classic HM d h f a n b c Hspec Hn Hnb)
          Hrow) as [_ [_ [_ [q [Hq Hsum]]]]].
        pose proof (hnw_mul_nat_output M classic HM d h f Hspec a n q Hq Ha) as HqN.
        right. split; [exact Hnon|]. exists n,q. split; [exact Hnb|]. split.
        -- exact (hnf_add_of_window M classic HM d h q a c Hmargin
             (proj1 Hspec) HqN Ha Hsum).
        -- split; [exact Ha|]. split; [exact Hn|]. split; [exact HqN|]. right.
           exists d. split; [exact Hd|]. split; [exact Hmargin|]. exists h,f. auto.
      * left. split; [|now right].
        exact (proj2 (proj2 (proj2 (proj1
          (hnw_mul_zero_iff M classic HM d h f a b c Hspec Hb0) Hrow)))).
Qed.

Theorem hnm_seed_compress M (classic : h_classical) (HM : hs_model M) a b c :
  hns_mul_lift M (hnm_seed M) a b c -> hss_rank_margin M 5 c -> hnm_seed M a b c.
Proof.
  intros [Ha [Hb [Hc [Hz|[Hnon [n [q [Hnb [Hsum Hseed]]]]]]]]] Hmargin.
  - split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|]. now left.
  - split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|]. right.
    pose proof (proj1 (proj2 Hseed)) as Hn.
    pose proof (proj1 (proj2 (proj2 Hseed))) as Hq.
    pose proof (hnm_seed_right_bound M classic HM a n q Hseed Hnon) as Hnq.
    pose proof (hnf_add_strict_left M classic HM q a c Hsum Hnon) as Hqc.
    destruct (hn_nat_rank_room M classic HM 4 c Hc Hmargin) as [d [Hd [Hdm Hcd]]].
    assert (Hqd : hs_membership M q d).
    { exact (proj1 (proj1 Hd) c Hcd q Hqc). }
    assert (Had : hs_membership M a d).
    { apply (hnf_ordinal_subset_in_transitive M classic HM a c d (proj1 Ha)
        (proj1 Hc)); [exact (proj2 (hnf_add_bounds M classic HM q a c Hsum))|
        exact (proj1 (proj1 Hd))|exact Hcd]. }
    assert (Hnd : hs_membership M n d).
    { exact (hnf_ordinal_subset_in_transitive M classic HM n q d (proj1 Hn)
        (proj1 Hq) Hnq (proj1 (proj1 Hd)) Hqd). }
    assert (Hnc : hs_membership M n c).
    { exact (hnw_subset_member M classic HM n q c (proj1 Hn) (proj1 Hq)
        (proj1 (proj1 Hc)) Hnq Hqc). }
    assert (Hbc : hss_subset M b c).
    { intros x Hx. apply Hnb in Hx as [E|Hxn].
      - exact (proj2 (hs_model_membership_congruent M classic HM x n c c E
          (hs_model_reflexive M HM c)) Hnc).
      - exact (proj1 (proj1 Hc) n Hnc x Hxn). }
    assert (Hbd : hs_membership M b d).
    { exact (hnf_ordinal_subset_in_transitive M classic HM b c d (proj1 Hb)
        (proj1 Hc) Hbc (proj1 (proj1 Hd)) Hcd). }
    destruct (hnw_mul_spec_exists M classic HM d (proj1 Hd) Hdm) as [h [f Hspec]].
    exists d. split; [exact (proj1 Hd)|]. split; [exact Hdm|]. exists h,f.
    split; [exact Hspec|].
    apply (proj2 (hnw_mul_successor_iff M classic HM d h f a n b c Hspec Hn Hnb)).
    split; [exact Had|]. split; [exact Hbd|]. split; [exact Hcd|]. exists q. split.
    + exact (hnm_seed_nonzero_in_graph M classic HM d h f a n q
        Hspec Hseed Hnon Had Hnd Hqd).
    + exact (hnf_add_reconstruct M classic HM d h q a c (proj1 Hspec) Hsum Hcd).
Qed.

Theorem hnm_lift_congr M (p q : hs_carrier M -> hs_carrier M -> hs_carrier M -> Prop) :
  (forall a b c, p a b c <-> q a b c) -> forall a b c,
  hns_mul_lift M p a b c <-> hns_mul_lift M q a b c.
Proof.
  intros H a b c. unfold hns_mul_lift. setoid_rewrite H. reflexivity.
Qed.

Theorem hnf_mul_stable M (classic : h_classical) (HM : hs_model M) a b c :
  hfg_mul M a b c <-> hns_mul_lift M (hfg_mul M) a b c.
Proof.
  apply (hnf_mul_stabilization M classic HM).
  - intros x y z H. apply (proj2 (hnf_mul_stage_lift M classic HM 0 x y z)).
    apply (proj2 (hnm_lift_congr M _ (hnm_seed M)
      (hnm_seed_denote M classic HM) x y z)).
    apply (hnm_seed_up M classic HM x y z), (proj1 (hnm_seed_denote M classic HM x y z)), H.
  - intros x y z H Hmargin. apply (proj2 (hnm_seed_denote M classic HM x y z)).
    apply (hnm_seed_compress M classic HM x y z); [|exact Hmargin].
    apply (proj1 (hnm_lift_congr M _ (hnm_seed M)
      (hnm_seed_denote M classic HM) x y z)).
    exact (proj1 (hnf_mul_stage_lift M classic HM 0 x y z) H).
Qed.

Theorem hnf_mul_successor M (classic : h_classical) (HM : hs_model M) a n b c :
  hss_successor M n b ->
  (hfg_mul M a b c <-> exists r, hfg_mul M a n r /\ hfg_add M r a c).
Proof.
  exact (hnf_mul_successor_from_stable M classic HM (hnf_mul_stable M classic HM) a n b c).
Qed.

Print Assumptions hnm_seed_up.
Print Assumptions hnm_seed_compress.
Print Assumptions hnf_mul_stable.
Print Assumptions hnf_mul_successor.
