(** Exponentiation through the exact five full-NAT extension stages.
    Positive predecessor values give the strict rank decrease needed by the
    shared finite stabilization theorem. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidScopedSemantics
  HFullNatGraphs HNativeFullNatSyntax HNativeFullNat HNativeFullNatWindowBridge
  HNativeHierarchy HNativeOrdinals HNativeBoundedGraphs HNativeAddition
  HNativeAdditionLaws HNativeArithmeticWindows HNativeArithmeticDenotation.
Import ListNotations.
Unset Implicit Arguments.

Theorem hne_seed_denote M (classic : h_classical) (HM : hs_model M) b c :
  hnf_exp_stage M 0 b c <-> hnw_exp_interior M b c.
Proof.
  exact (hnas_exp_interior_denote M classic HM (hs_slots M [b;c])).
Qed.

Theorem hne_seed_up M (classic : h_classical) (HM : hs_model M) b c :
  hnf_exp_stage M 0 b c -> hnf_exp_stage M 1 b c.
Proof.
  rewrite (hne_seed_denote M classic HM).
  intro Hinter. destruct (hnw_exp_interior_bounds M classic HM b c Hinter) as [Hb [Hc Hrest]].
  apply (proj2 (hnf_exp_stage_lift M classic HM 0 b c)). unfold hns_exp_lift.
  split; [exact Hb|]. split; [exact Hc|].
  destruct Hinter as [d [Hd [Hmargin [h [f [Hspec Hrow]]]]]].
  destruct (proj2 Hb b (or_intror (hs_model_reflexive M HM b))) as [[n [_ Hnb]]|Hz].
  - pose proof (hss_nat_member M classic HM b n Hb (hss_successor_member M HM n b Hnb)) as Hn.
    destruct (proj1 (hnw_exp_successor_iff M classic HM d h f b n b c Hspec Hn Hnb) Hrow)
      as [_ [_ [_ [q [Hprev Hstep]]]]].
    pose proof (proj1 (hnw_exp_output M classic HM d h f Hspec b n q Hprev)) as Hq.
    right. exists n,q. split; [exact Hnb|]. split.
    + exact (hnf_add_of_window M classic HM d h q q c Hmargin (proj1 Hspec) Hq Hq Hstep).
    + apply (proj2 (hne_seed_denote M classic HM n q)).
      exact (hnw_exp_interior_of_row M classic HM d h f b n q Hmargin Hspec Hprev).
  - left. split; [exact Hz|].
    exact (proj2 (proj2 (proj2
      (proj1 (hnw_exp_zero_iff M classic HM d h f b b c Hspec Hz) Hrow)))).
Qed.

Theorem hne_stage_positive M (classic : h_classical) (HM : hs_model M) n :
  forall b c, hnf_exp_stage M n b c -> ~ hss_empty M c.
Proof.
  induction n as [|n IH]; intros b c H.
  - apply (hne_seed_denote M classic HM) in H.
    exact (proj1 (proj2 (proj2 (hnw_exp_interior_bounds M classic HM b c H)))).
  - apply (hnf_exp_stage_lift M classic HM) in H as [_ [_ [[_ Hone]|[j [q [_ [Hqq Hprev]]]]]]].
    + exact (hnf_one_nonempty M classic HM c Hone).
    + intro Hempty. apply (Hempty q).
      exact (hnf_add_strict_left M classic HM q q c Hqq (IH j q Hprev)).
Qed.

Theorem hne_successor_subset M (classic : h_classical) (HM : hs_model M) n b q :
  hss_transitive M q -> hss_successor M n b -> hs_membership M n q -> hss_subset M b q.
Proof.
  intros Hq Hnb Hnq x Hx. apply Hnb in Hx as [E|Hxn].
  - exact (proj2 (hs_model_membership_congruent M classic HM x n q q E
      (hs_model_reflexive M HM q)) Hnq).
  - exact (Hq n Hnq x Hxn).
Qed.

Theorem hne_seed_compress M (classic : h_classical) (HM : hs_model M) b c :
  hnf_exp_stage M 1 b c -> hss_rank_margin M 5 c -> hnf_exp_stage M 0 b c.
Proof.
  rewrite (hnf_exp_stage_lift M classic HM 0), (hne_seed_denote M classic HM).
  intros [Hb [Hc Hstep]] Hmargin.
  destruct (hn_nat_rank_room M classic HM 4 c Hc Hmargin) as [d [Hd [Hdm Hcd]]].
  destruct (hnw_exp_spec_exists M classic HM d (proj1 Hd) Hdm) as [h [f Hspec]].
  exists d. split; [exact (proj1 Hd)|]. split; [exact Hdm|]. exists h,f. split; [exact Hspec|].
  destruct Hstep as [[Hz Hone]|[n [q [Hnb [Hqq Hprev]]]]].
  - assert (Hbd : hs_membership M b d).
    { apply (hnf_ordinal_subset_in_transitive M classic HM b c d (proj1 Hb) (proj1 Hc));
        [intros x Hx; exfalso; exact (Hz x Hx)|exact (proj1 (proj1 Hd))|exact Hcd]. }
    apply (proj2 (hnw_exp_zero_iff M classic HM d h f b b c Hspec Hz)). auto.
  - apply (hne_seed_denote M classic HM) in Hprev.
    destruct (hnw_exp_interior_bounds M classic HM n q Hprev) as [Hn [Hq [Hpositive Hnq]]].
    pose proof (hnf_add_strict_left M classic HM q q c Hqq Hpositive) as Hqc.
    pose proof (proj1 (proj1 Hd) c Hcd q Hqc) as Hqd.
    assert (Hbd : hs_membership M b d).
    { exact (hnf_ordinal_subset_in_transitive M classic HM b q d (proj1 Hb) (proj1 Hq)
        (hne_successor_subset M classic HM n b q (proj1 (proj1 Hq)) Hnb Hnq)
        (proj1 (proj1 Hd)) Hqd). }
    apply (proj2 (hnw_exp_successor_iff M classic HM d h f b n b c Hspec Hn Hnb)).
    split; [exact Hbd|]. split; [exact Hbd|]. split; [exact Hcd|]. exists q. split.
    + apply (hnw_exp_rebase M classic HM d h f Hspec n n q b); [|exact Hbd].
      exact (hnw_exp_interior_in_graph M classic HM d h f n q Hspec Hprev Hqd).
    + exact (hnf_add_reconstruct M classic HM d h q q c (proj1 Hspec) Hqq Hcd).
Qed.

Theorem hnf_exp_stable M (classic : h_classical) (HM : hs_model M) b c :
  hfg_exp M b c <-> hns_exp_lift M (hfg_exp M) b c.
Proof.
  exact (hnf_exp_stabilization M classic HM (hne_seed_up M classic HM)
    (hne_stage_positive M classic HM) (hne_seed_compress M classic HM) b c).
Qed.

Theorem hnf_exp_successor M (classic : h_classical) (HM : hs_model M) n b c :
  hss_successor M n b ->
  (hfg_exp M b c <-> exists r, hfg_exp M n r /\ hfg_add M r r c).
Proof.
  exact (hnf_exp_successor_from_stable M classic HM (hnf_exp_stable M classic HM) n b c).
Qed.

Print Assumptions hne_seed_up.
Print Assumptions hne_stage_positive.
Print Assumptions hne_seed_compress.
Print Assumptions hnf_exp_stable.
Print Assumptions hnf_exp_successor.
