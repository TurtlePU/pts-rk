(** Concrete multiplication and exponentiation windows.  Their graphs are
    bounded natural iterations over the actual bounded addition graph. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HFullNatGraphs HNativeHierarchy HNativeOrdinals HNativeBoundedGraphs
  HNativeIteration HNativeIterationInduction HNativeAdditionBase HNativeAddition
  HNativeAdditionLaws HNativeFullNatSyntax
  HNativeArithmeticSyntax.
Import ListNotations.
Unset Implicit Arguments.

Definition hnw_mul_step := hnas_fixed_step_template hns_mul_step_template.
Definition hnw_exp_step := hnas_fixed_step_template hns_exp_step_template.
Definition hnw_mul_rec M d h f :=
  hni_rec M d (fun _ => h) hns_mul_base_template hnw_mul_step f.
Definition hnw_exp_rec M d h f :=
  hni_rec M d (fun _ => h) hns_exp_base_template hnw_exp_step f.
Definition hnw_mul_spec M d h f := hna_spec M d h /\ hnb_no_junk M d f /\
  hna_functional M f /\ hnw_mul_rec M d h f.
Definition hnw_exp_spec M d h f := hna_spec M d h /\ hnb_no_junk M d f /\
  hna_functional M f /\ hnw_exp_rec M d h f.
Definition hnw_mul_window M d a b c := hss_ordinal M d /\ hss_rank_margin M 4 d /\
  exists h f, hnw_mul_spec M d h f /\ hnb_rel M f a b c.
Definition hnw_exp_window M d b c := hss_ordinal M d /\ hss_rank_margin M 4 d /\
  exists h f, hnw_exp_spec M d h f /\ hnb_rel M f b b c.
Definition hnw_mul_interior M a b c := exists d, hnw_mul_window M d a b c.
Definition hnw_exp_interior M b c := exists d, hnw_exp_window M d b c.

Theorem hnw_mul_base_denote M rho a c :
  hnb_eval2 M rho hns_mul_base_template a c <-> hss_empty M c.
Proof. unfold hnb_eval2, hns_mul_base_template. rewrite hss_empty_denote. reflexivity. Qed.
Theorem hnw_exp_base_denote M rho a c :
  hnb_eval2 M rho hns_exp_base_template a c <-> hfg_one M c.
Proof.
  unfold hnb_eval2, hns_exp_base_template. rewrite hfg_one_formula_denote. reflexivity.
Qed.
Theorem hnw_mul_step_denote M (classic : h_classical) h a n q c :
  hnb_eval4 M (fun _ => h) hnw_mul_step a n q c <-> hnb_rel M h q a c.
Proof.
  change (hnb_eval4 M (fun _ => h)
    (h_relation_formula (Var 4) (Var 2) (Var 0) (Var 3)) a n q c <-> hnb_rel M h q a c).
  unfold hnb_eval4. rewrite (hnb_relation_formula_denote M classic). reflexivity.
Qed.
Theorem hnw_exp_step_denote M (classic : h_classical) h a n q c :
  hnb_eval4 M (fun _ => h) hnw_exp_step a n q c <-> hnb_rel M h q q c.
Proof.
  change (hnb_eval4 M (fun _ => h)
    (h_relation_formula (Var 4) (Var 2) (Var 2) (Var 3)) a n q c <-> hnb_rel M h q q c).
  unfold hnb_eval4. rewrite (hnb_relation_formula_denote M classic). reflexivity.
Qed.

Theorem hnw_empty_unique M (classic : h_classical) (HM : hs_model M) a b :
  hss_empty M a -> hss_empty M b -> hs_equality M a b.
Proof.
  intros Ha Hb. apply (proj2 (hs_model_extensionality M classic HM a b)).
  intro x. split; intro H; [exfalso;exact (Ha x H)|exfalso;exact (Hb x H)].
Qed.
Theorem hnw_empty_nat M (classic : h_classical) (HM : hs_model M) a :
  hss_empty M a -> hss_nat M a.
Proof.
  intro Ha. split.
  - split; intros x Hx; exfalso; exact (Ha x Hx).
  - intros x [Hx|E]; [exfalso;exact (Ha x Hx)|]. right. intros z Hz.
    apply (Ha z), (proj1 (hs_model_membership_congruent M classic HM z z x a
      (hs_model_reflexive M HM z) E)), Hz.
Qed.
Theorem hnw_one_unique M (classic : h_classical) (HM : hs_model M) a b :
  hfg_one M a -> hfg_one M b -> hs_equality M a b.
Proof.
  rewrite !(hfg_one_adequate M classic). intros [z [Hz Hza]] [w [Hw Hwb]].
  pose proof (hnw_empty_unique M classic HM z w Hz Hw) as E.
  apply (hss_successor_unique M classic HM w a b); [|exact Hwb].
  intro x. rewrite <- (hs_model_equality_congruent M HM x x z w
    (hs_model_reflexive M HM x) E).
  rewrite <- (hs_model_membership_congruent M classic HM x x z w
    (hs_model_reflexive M HM x) E). apply Hza.
Qed.
Theorem hnw_one_nat M (classic : h_classical) (HM : hs_model M) a :
  hfg_one M a -> hss_nat M a.
Proof.
  rewrite (hfg_one_adequate M classic). intros [z [Hz Hza]].
  exact (hss_nat_successor M classic HM z a (hnw_empty_nat M classic HM z Hz) Hza).
Qed.
Theorem hnw_one_positive M (classic : h_classical) (HM : hs_model M) a :
  hfg_one M a -> ~ hss_empty M a.
Proof.
  rewrite (hfg_one_adequate M classic). intros [z [_ Hza]] Ha.
  exact (Ha z (hss_successor_member M HM z a Hza)).
Qed.

Theorem hnw_mul_graph_exists M (classic : h_classical) (HM : hs_model M) d h :
  hna_spec M d h -> hss_rank_margin M 4 d -> exists f, hnw_mul_spec M d h f.
Proof.
  intros Hh Hmargin.
  destruct (hni_exists M classic HM d (fun _ => h) hns_mul_base_template hnw_mul_step
    (proj1 (proj1 Hh)) Hmargin eq_refl eq_refl) as [f [Hnj Hr]].
  exists f. split; [exact Hh|]. split; [exact Hnj|]. split; [|exact Hr].
  refine (hni_functional M classic HM d (fun _ => h) hns_mul_base_template hnw_mul_step f _ _ Hr).
  - intros a c c'. rewrite !hnw_mul_base_denote. apply hnw_empty_unique; assumption.
  - intros a n q c c'. rewrite !(hnw_mul_step_denote M classic).
    exact (proj1 (proj2 (proj2 Hh)) q a c c').
Qed.
Theorem hnw_exp_graph_exists M (classic : h_classical) (HM : hs_model M) d h :
  hna_spec M d h -> hss_rank_margin M 4 d -> exists f, hnw_exp_spec M d h f.
Proof.
  intros Hh Hmargin.
  destruct (hni_exists M classic HM d (fun _ => h) hns_exp_base_template hnw_exp_step
    (proj1 (proj1 Hh)) Hmargin eq_refl eq_refl) as [f [Hnj Hr]].
  exists f. split; [exact Hh|]. split; [exact Hnj|]. split; [|exact Hr].
  refine (hni_functional M classic HM d (fun _ => h) hns_exp_base_template hnw_exp_step f _ _ Hr).
  - intros a c c'. rewrite !hnw_exp_base_denote. apply hnw_one_unique; assumption.
  - intros a n q c c'. rewrite !(hnw_exp_step_denote M classic).
    exact (proj1 (proj2 (proj2 Hh)) q q c c').
Qed.
Theorem hnw_mul_spec_exists M (classic : h_classical) (HM : hs_model M) d :
  hss_ordinal M d -> hss_rank_margin M 4 d -> exists h f, hnw_mul_spec M d h f.
Proof.
  intros Hd Hmargin. destruct (hna_spec_exists M classic HM d Hd Hmargin) as [h Hh].
  destruct (hnw_mul_graph_exists M classic HM d h Hh Hmargin) as [f Hf]. exists h,f. exact Hf.
Qed.
Theorem hnw_exp_spec_exists M (classic : h_classical) (HM : hs_model M) d :
  hss_ordinal M d -> hss_rank_margin M 4 d -> exists h f, hnw_exp_spec M d h f.
Proof.
  intros Hd Hmargin. destruct (hna_spec_exists M classic HM d Hd Hmargin) as [h Hh].
  destruct (hnw_exp_graph_exists M classic HM d h Hh Hmargin) as [f Hf]. exists h,f. exact Hf.
Qed.

Theorem hnw_mul_range M d h f a b c : hnw_mul_spec M d h f -> hnb_rel M f a b c ->
  hs_membership M a d /\ hs_membership M b d /\ hs_membership M c d /\ hss_nat M b.
Proof.
  intros [_ [_ [_ Hrec]]]. exact (hni_rec_range M d (fun _ => h)
    hns_mul_base_template hnw_mul_step f a b c Hrec).
Qed.
Theorem hnw_exp_range M d h f a b c : hnw_exp_spec M d h f -> hnb_rel M f a b c ->
  hs_membership M a d /\ hs_membership M b d /\ hs_membership M c d /\ hss_nat M b.
Proof.
  intros [_ [_ [_ Hrec]]]. exact (hni_rec_range M d (fun _ => h)
    hns_exp_base_template hnw_exp_step f a b c Hrec).
Qed.

Theorem hnw_mul_zero_iff M (classic : h_classical) (HM : hs_model M) d h f a b c :
  hnw_mul_spec M d h f -> hss_empty M b ->
  (hnb_rel M f a b c <-> hs_membership M a d /\ hs_membership M b d /\
    hs_membership M c d /\ hss_empty M c).
Proof.
  intros [_ [_ [_ Hr]]] Hb.
  rewrite (hni_zero_iff M classic HM d (fun _ => h) hns_mul_base_template
    hnw_mul_step f a b c Hr Hb), hnw_mul_base_denote.
  pose proof (hnw_empty_nat M classic HM b Hb). tauto.
Qed.
Theorem hnw_exp_zero_iff M (classic : h_classical) (HM : hs_model M) d h f a b c :
  hnw_exp_spec M d h f -> hss_empty M b ->
  (hnb_rel M f a b c <-> hs_membership M a d /\ hs_membership M b d /\
    hs_membership M c d /\ hfg_one M c).
Proof.
  intros [_ [_ [_ Hr]]] Hb.
  rewrite (hni_zero_iff M classic HM d (fun _ => h) hns_exp_base_template
    hnw_exp_step f a b c Hr Hb), hnw_exp_base_denote.
  pose proof (hnw_empty_nat M classic HM b Hb). tauto.
Qed.
Theorem hnw_mul_successor_iff M (classic : h_classical) (HM : hs_model M) d h f a n b c :
  hnw_mul_spec M d h f -> hss_nat M n -> hss_successor M n b ->
  (hnb_rel M f a b c <-> hs_membership M a d /\ hs_membership M b d /\
    hs_membership M c d /\ exists q, hnb_rel M f a n q /\ hnb_rel M h q a c).
Proof.
  intros [_ [_ [_ Hr]]] Hn Hnb.
  rewrite (hni_successor_iff M classic HM d (fun _ => h) hns_mul_base_template
    hnw_mul_step f a n b c Hr Hn Hnb).
  setoid_rewrite (hnw_mul_step_denote M classic). reflexivity.
Qed.
Theorem hnw_exp_successor_iff M (classic : h_classical) (HM : hs_model M) d h f a n b c :
  hnw_exp_spec M d h f -> hss_nat M n -> hss_successor M n b ->
  (hnb_rel M f a b c <-> hs_membership M a d /\ hs_membership M b d /\
    hs_membership M c d /\ exists q, hnb_rel M f a n q /\ hnb_rel M h q q c).
Proof.
  intros [_ [_ [_ Hr]]] Hn Hnb.
  rewrite (hni_successor_iff M classic HM d (fun _ => h) hns_exp_base_template
    hnw_exp_step f a n b c Hr Hn Hnb).
  setoid_rewrite (hnw_exp_step_denote M classic). reflexivity.
Qed.

Theorem hnw_mul_agreement M (classic : h_classical) (HM : hs_model M) d e h k f g :
  hnw_mul_spec M d h f -> hnw_mul_spec M e k g ->
  forall a b c v, hnb_rel M f a b c -> hnb_rel M g a b v -> hs_equality M c v.
Proof.
  intros [Hh [_ [_ Hf]]] [Hk [_ [_ Hg]]].
  refine (hni_agreement_between M classic HM (fun _ => h) hns_mul_base_template hnw_mul_step
    (fun _ => k) hns_mul_base_template hnw_mul_step f g _ _
    (hni_rec_forward M d _ _ _ f Hf) (hni_rec_forward M e _ _ _ g Hg)).
  - intros a c v. rewrite !hnw_mul_base_denote. apply hnw_empty_unique; assumption.
  - intros a n q c v. rewrite !(hnw_mul_step_denote M classic).
    exact (hna_spec_agreement M classic HM d e h k q a c v Hh Hk).
Qed.
Theorem hnw_exp_agreement M (classic : h_classical) (HM : hs_model M) d e h k f g :
  hnw_exp_spec M d h f -> hnw_exp_spec M e k g ->
  forall a b c v, hnb_rel M f a b c -> hnb_rel M g a b v -> hs_equality M c v.
Proof.
  intros [Hh [_ [_ Hf]]] [Hk [_ [_ Hg]]].
  refine (hni_agreement_between M classic HM (fun _ => h) hns_exp_base_template hnw_exp_step
    (fun _ => k) hns_exp_base_template hnw_exp_step f g _ _
    (hni_rec_forward M d _ _ _ f Hf) (hni_rec_forward M e _ _ _ g Hg)).
  - intros a c v. rewrite !hnw_exp_base_denote. apply hnw_one_unique; assumption.
  - intros a n q c v. rewrite !(hnw_exp_step_denote M classic).
    exact (hna_spec_agreement M classic HM d e h k q q c v Hh Hk).
Qed.

Theorem hnw_subset_member M (classic : h_classical) (HM : hs_model M) a b c :
  hss_ordinal M a -> hss_ordinal M b -> hss_transitive M c ->
  hss_subset M a b -> hs_membership M b c -> hs_membership M a c.
Proof.
  intros Ha Hb Hc Hab Hbc.
  destruct (hn_ordinal_subset_le M classic HM a b Ha Hb Hab) as [E|Hab'].
  - apply (proj2 (hs_model_membership_congruent M classic HM a b c c E
      (hs_model_reflexive M HM c))). exact Hbc.
  - exact (Hc b Hbc a Hab').
Qed.

Theorem hnw_mul_reconstruct M (classic : h_classical) (HM : hs_model M) d e h k f g :
  hnw_mul_spec M d h f -> hnw_mul_spec M e k g ->
  forall a b c, hnb_rel M f a b c -> hs_membership M a e -> hs_membership M b e ->
    hs_membership M c e -> hnb_rel M g a b c.
Proof.
  intros [Hh [_ [_ Hf]]] [Hk [_ [_ Hg]]].
  refine (hni_bounded_recovery M classic HM (fun _ => h) hns_mul_base_template hnw_mul_step
    (fun _ => k) hns_mul_base_template hnw_mul_step f g e
    (hni_rec_forward M d _ _ _ f Hf) Hg (proj1 (proj1 Hk)) _ _).
  - intros a c. rewrite !hnw_mul_base_denote. tauto.
  - intros a n q c _ Hvalue Ha Hc. apply (proj1 (hnw_mul_step_denote M classic h a n q c)) in Hvalue.
    destruct (hna_spec_ordinal_values M classic HM d h q a c Hh Hvalue) as [HqO [_ HcO]].
    assert (Hq : hs_membership M q e).
    { exact (hnw_subset_member M classic HM q c e HqO HcO (proj1 (proj1 Hk))
        (hna_spec_left_bound M d h q a c Hh Hvalue) Hc). }
    split; [exact Hq|]. apply (proj2 (hnw_mul_step_denote M classic k a n q c)).
    exact (hna_spec_reconstruct M classic HM d e h k q Hh Hk a c Hvalue Hq Ha Hc).
Qed.

Theorem hnw_exp_reconstruct M (classic : h_classical) (HM : hs_model M) d e h k f g :
  hnw_exp_spec M d h f -> hnw_exp_spec M e k g ->
  forall a b c, hnb_rel M f a b c -> hs_membership M a e -> hs_membership M b e ->
    hs_membership M c e -> hnb_rel M g a b c.
Proof.
  intros [Hh [_ [_ Hf]]] [Hk [_ [_ Hg]]].
  refine (hni_bounded_recovery M classic HM (fun _ => h) hns_exp_base_template hnw_exp_step
    (fun _ => k) hns_exp_base_template hnw_exp_step f g e
    (hni_rec_forward M d _ _ _ f Hf) Hg (proj1 (proj1 Hk)) _ _).
  - intros a c. rewrite !hnw_exp_base_denote. tauto.
  - intros a n q c _ Hvalue Ha Hc. apply (proj1 (hnw_exp_step_denote M classic h a n q c)) in Hvalue.
    destruct (hna_spec_ordinal_values M classic HM d h q q c Hh Hvalue) as [HqO [_ HcO]].
    assert (Hq : hs_membership M q e).
    { exact (hnw_subset_member M classic HM q c e HqO HcO (proj1 (proj1 Hk))
        (hna_spec_left_bound M d h q q c Hh Hvalue) Hc). }
    split; [exact Hq|]. apply (proj2 (hnw_exp_step_denote M classic k a n q c)).
    exact (hna_spec_reconstruct M classic HM d e h k q Hh Hk q c Hvalue Hq Hq Hc).
Qed.

Theorem hnw_mul_nat_output M (classic : h_classical) (HM : hs_model M) d h f :
  hnw_mul_spec M d h f -> forall a b c,
  hnb_rel M f a b c -> hss_nat M a -> hss_nat M c.
Proof.
  intros [Hh [_ [_ Hr]]].
  apply (hni_row_induction M classic HM (fun _ => h) hns_mul_base_template hnw_mul_step f
    (fun a b c => hss_nat M a -> hss_nat M c)).
  - exists (Imp (hns_nat (Var 0)) (hns_nat (Var 2))), (fun _ => hs_default M).
    split; [reflexivity|]. intros a b c. unfold hnb_eval3.
    rewrite hss_denote_imp, !(hns_nat_denote M classic). reflexivity.
  - exact (hni_rec_forward M d _ _ _ f Hr).
  - intros a b c _ _ Hc _. apply hnw_empty_nat; [exact classic|exact HM|].
    now apply hnw_mul_base_denote in Hc.
  - intros a b c n q _ _ _ Hstep IH Ha.
    apply (hna_spec_nat_output M classic HM d h q Hh (IH Ha) a c Ha).
    now apply (proj1 (hnw_mul_step_denote M classic h a n q c)).
Qed.

Theorem hnw_mul_left_zero M (classic : h_classical) (HM : hs_model M) d h f :
  hnw_mul_spec M d h f -> forall a b c,
  hnb_rel M f a b c -> hss_empty M a -> hss_empty M c.
Proof.
  intros [Hh [_ [_ Hr]]].
  apply (hni_row_induction M classic HM (fun _ => h) hns_mul_base_template hnw_mul_step f
    (fun a b c => hss_empty M a -> hss_empty M c)).
  - exists (Imp (empty (Var 0)) (empty (Var 2))), (fun _ => hs_default M).
    split; [reflexivity|]. intros a b c. unfold hnb_eval3.
    rewrite hss_denote_imp, !hss_empty_denote. reflexivity.
  - exact (hni_rec_forward M d _ _ _ f Hr).
  - intros a b c _ _ Hc _. now apply hnw_mul_base_denote in Hc.
  - intros a b c n q _ _ _ Hstep IH Ha.
    apply (proj1 (hnw_mul_step_denote M classic h a n q c)) in Hstep.
    pose proof (proj1 (hna_spec_zero M classic HM d h q a c Hh Ha) Hstep) as Hzero.
    destruct Hzero as [_ [_ [_ E]]]. intros x Hx.
    apply (IH Ha x), (proj1 (hs_model_membership_congruent M classic HM x x c q
      (hs_model_reflexive M HM x) E)), Hx.
Qed.

Theorem hnw_mul_left_bound M (classic : h_classical) (HM : hs_model M) d h f a b c :
  hnw_mul_spec M d h f -> hnb_rel M f a b c -> ~ hss_empty M b -> hss_subset M a c.
Proof.
  intros [Hh [_ [_ Hr]]] Hrow Hb.
  destruct (hni_rec_forward M d _ _ _ f Hr a b c Hrow) as [_ [[Hempty _]|[n [q [_ [_ Hstep]]]]]].
  - exfalso. exact (Hb Hempty).
  - apply (hna_spec_right_bound M classic HM d h q Hh a c).
    now apply (proj1 (hnw_mul_step_denote M classic h a n q c)).
Qed.

Theorem hnw_mul_right_bound M (classic : h_classical) (HM : hs_model M) d h f :
  hnw_mul_spec M d h f -> forall a b c,
  hnb_rel M f a b c -> ~ hss_empty M a -> hss_subset M b c.
Proof.
  intros [Hh [_ [_ Hr]]].
  apply (hni_row_induction M classic HM (fun _ => h) hns_mul_base_template hnw_mul_step f
    (fun a b c => ~ hss_empty M a -> hss_subset M b c)).
  - exists (Imp (Not (empty (Var 0))) (subset (Var 1) (Var 2))), (fun _ => hs_default M).
    split; [reflexivity|]. intros a b c. unfold hnb_eval3.
    rewrite hss_denote_imp, hss_denote_not, hss_empty_denote, hss_subset_denote. reflexivity.
  - exact (hni_rec_forward M d _ _ _ f Hr).
  - intros a b c _ Hb _ _ x Hx. exfalso. exact (Hb x Hx).
  - intros a b c n q Hb Hnb _ Hstep IH Ha.
    apply (proj1 (hnw_mul_step_denote M classic h a n q c)) in Hstep.
    destruct (hna_spec_ordinal_values M classic HM d h q a c Hh Hstep) as [HqO [_ HcO]].
    pose proof (hna_spec_strict_left M classic HM d h q a c Hh Hstep Ha) as Hqc.
    pose proof (hss_nat_member M classic HM b n Hb (hss_successor_member M HM n b Hnb)) as Hn.
    pose proof (hnw_subset_member M classic HM n q c (proj1 Hn) HqO (proj1 HcO)
      (IH Ha) Hqc) as Hnc.
    intros x Hx. apply Hnb in Hx as [E|Hxn].
    + apply (proj2 (hs_model_membership_congruent M classic HM x n c c E
        (hs_model_reflexive M HM c))). exact Hnc.
    + exact (proj1 HcO q Hqc x (IH Ha x Hxn)).
Qed.

Theorem hnw_exp_output M (classic : h_classical) (HM : hs_model M) d h f :
  hnw_exp_spec M d h f -> forall a b c, hnb_rel M f a b c ->
    hss_nat M c /\ ~ hss_empty M c /\ hs_membership M b c.
Proof.
  intros [Hh [_ [_ Hr]]].
  apply (hni_row_induction M classic HM (fun _ => h) hns_exp_base_template hnw_exp_step f
    (fun a b c => hss_nat M c /\ ~ hss_empty M c /\ hs_membership M b c)).
  - exists (And (hns_nat (Var 2)) (And (Not (empty (Var 2))) (mem (Var 1) (Var 2)))),
      (fun _ => hs_default M).
    split; [reflexivity|]. intros a b c. unfold hnb_eval3.
    rewrite !(hss_denote_and M classic), (hns_nat_denote M classic),
      hss_denote_not, hss_empty_denote, hss_denote_mem. reflexivity.
  - exact (hni_rec_forward M d _ _ _ f Hr).
  - intros a b c _ Hb Hbase. apply hnw_exp_base_denote in Hbase.
    split; [exact (hnw_one_nat M classic HM c Hbase)|]. split.
    + exact (hnw_one_positive M classic HM c Hbase).
    + destruct (proj1 (hfg_one_adequate M classic c) Hbase) as [z [Hz Hzc]].
      pose proof (hnw_empty_unique M classic HM b z Hb Hz) as E.
      apply (proj2 (hs_model_membership_congruent M classic HM b z c c E
        (hs_model_reflexive M HM c))). exact (hss_successor_member M HM z c Hzc).
  - intros a b c n q Hb Hnb _ Hstep [Hq [Hpositive Hnq]].
    apply (proj1 (hnw_exp_step_denote M classic h a n q c)) in Hstep.
    pose proof (hna_spec_nat_output M classic HM d h q Hh Hq q c Hq Hstep) as Hc.
    pose proof (hna_spec_strict_left M classic HM d h q q c Hh Hstep Hpositive) as Hqc.
    split; [exact Hc|]. split; [intro Hempty;exact (Hempty q Hqc)|].
    refine (hnw_subset_member M classic HM b q c (proj1 Hb) (proj1 Hq) (proj1 (proj1 Hc))
      _ Hqc). intros x Hx. apply Hnb in Hx as [E|Hxn].
    + apply (proj2 (hs_model_membership_congruent M classic HM x n q q E
        (hs_model_reflexive M HM q))). exact Hnq.
    + exact (proj1 (proj1 Hq) n Hnq x Hxn).
Qed.

Theorem hnw_mul_ordinal_values M d h f a b c :
  hnw_mul_spec M d h f -> hnb_rel M f a b c ->
  hss_ordinal M a /\ hss_ordinal M b /\ hss_ordinal M c.
Proof.
  intros Hspec Hrow. destruct (hnw_mul_range M d h f a b c Hspec Hrow) as [Ha [Hb [Hc _]]].
  pose proof (proj1 (proj1 Hspec)) as Hd.
  split; [exact (hn_ordinal_member M d a Hd Ha)|].
  split; [exact (hn_ordinal_member M d b Hd Hb)|exact (hn_ordinal_member M d c Hd Hc)].
Qed.

Theorem hnw_mul_output_zero_iff M (classic : h_classical) (HM : hs_model M) d h f a b c :
  hnw_mul_spec M d h f -> hnb_rel M f a b c ->
  (hss_empty M c <-> hss_empty M a \/ hss_empty M b).
Proof.
  intros Hspec Hrow. split.
  - intro Hc. assert (Hb : hss_empty M b \/ ~ hss_empty M b) by (apply classic; tauto).
    destruct Hb as [Hb|Hb]; [now right|]. left. intros x Hx.
    exact (Hc x (hnw_mul_left_bound M classic HM d h f a b c Hspec Hrow Hb x Hx)).
  - intros [Ha|Hb].
    + exact (hnw_mul_left_zero M classic HM d h f Hspec a b c Hrow Ha).
    + apply (proj1 (hnw_mul_zero_iff M classic HM d h f a b c Hspec Hb)) in Hrow. tauto.
Qed.

Theorem hnw_mul_interior_in_graph M (classic : h_classical) (HM : hs_model M) e k g a b c :
  hnw_mul_spec M e k g -> hnw_mul_interior M a b c ->
  hs_membership M a e -> hs_membership M b e -> hs_membership M c e -> hnb_rel M g a b c.
Proof.
  intros Htarget [d [_ [_ [h [f [Hspec Hrow]]]]]] Ha Hb Hc.
  exact (hnw_mul_reconstruct M classic HM d e h k f g Hspec Htarget a b c Hrow Ha Hb Hc).
Qed.

Theorem hnw_mul_interior_nonzero_in_graph M (classic : h_classical) (HM : hs_model M)
    e k g a b c : hnw_mul_spec M e k g -> hnw_mul_interior M a b c ->
  ~ hss_empty M a -> ~ hss_empty M b -> hs_membership M c e -> hnb_rel M g a b c.
Proof.
  intros Htarget [d [Hd [Hmargin [h [f [Hspec Hrow]]]]]] Ha Hb Hc.
  destruct (hnw_mul_ordinal_values M d h f a b c Hspec Hrow) as [HaO [HbO HcO]].
  pose proof (proj1 (proj1 (proj1 Htarget))) as He.
  apply (hnw_mul_reconstruct M classic HM d e h k f g Hspec Htarget a b c Hrow).
  - exact (hnw_subset_member M classic HM a c e HaO HcO He
      (hnw_mul_left_bound M classic HM d h f a b c Hspec Hrow Hb) Hc).
  - exact (hnw_subset_member M classic HM b c e HbO HcO He
      (hnw_mul_right_bound M classic HM d h f Hspec a b c Hrow Ha) Hc).
  - exact Hc.
Qed.

Theorem hnw_mul_interior_at M (classic : h_classical) (HM : hs_model M) e a b c :
  hss_ordinal M e -> hss_rank_margin M 4 e -> hnw_mul_interior M a b c ->
  hs_membership M a e -> hs_membership M b e -> hs_membership M c e -> hnw_mul_window M e a b c.
Proof.
  intros He Hmargin Hinter Ha Hb Hc.
  destruct (hnw_mul_spec_exists M classic HM e He Hmargin) as [h [f Hspec]].
  split; [exact He|]. split; [exact Hmargin|]. exists h,f. split; [exact Hspec|].
  exact (hnw_mul_interior_in_graph M classic HM e h f a b c Hspec Hinter Ha Hb Hc).
Qed.

Theorem hnw_exp_interior_bounds M (classic : h_classical) (HM : hs_model M) b c :
  hnw_exp_interior M b c -> hss_nat M b /\ hss_nat M c /\
    ~ hss_empty M c /\ hs_membership M b c.
Proof.
  intros [d [_ [_ [h [f [Hspec Hrow]]]]]].
  destruct (hnw_exp_range M d h f b b c Hspec Hrow) as [_ [_ [_ Hb]]].
  split; [exact Hb|]. exact (hnw_exp_output M classic HM d h f Hspec b b c Hrow).
Qed.

Theorem hnw_exp_interior_in_graph M (classic : h_classical) (HM : hs_model M) e k g b c :
  hnw_exp_spec M e k g -> hnw_exp_interior M b c ->
  hs_membership M c e -> hnb_rel M g b b c.
Proof.
  intros Htarget Hinter Hc.
  pose proof (proj2 (proj2 (proj2 (hnw_exp_interior_bounds M classic HM b c Hinter)))) as Hbc.
  pose proof (proj1 (proj1 (proj1 Htarget)) c Hc b Hbc) as Hb.
  destruct Hinter as [d [_ [_ [h [f [Hspec Hrow]]]]]].
  exact (hnw_exp_reconstruct M classic HM d e h k f g Hspec Htarget b b c Hrow Hb Hb Hc).
Qed.

Theorem hnw_exp_interior_at M (classic : h_classical) (HM : hs_model M) e b c :
  hss_ordinal M e -> hss_rank_margin M 4 e -> hnw_exp_interior M b c ->
  hs_membership M c e -> hnw_exp_window M e b c.
Proof.
  intros He Hmargin Hinter Hc.
  destruct (hnw_exp_spec_exists M classic HM e He Hmargin) as [h [f Hspec]].
  split; [exact He|]. split; [exact Hmargin|]. exists h,f. split; [exact Hspec|].
  exact (hnw_exp_interior_in_graph M classic HM e h f b c Hspec Hinter Hc).
Qed.

Theorem hnw_exp_rebase M (classic : h_classical) (HM : hs_model M) d h f :
  hnw_exp_spec M d h f -> forall a b c a', hnb_rel M f a b c ->
    hs_membership M a' d -> hnb_rel M f a' b c.
Proof.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  intro Hspec. destruct Hspec as [Hh [Hnj [Hfun Hr]]].
  assert (Hall : forall a b c, hnb_rel M f a b c -> forall a',
    hs_membership M a' d -> hs_membership M b d -> hs_membership M c d -> hnb_rel M f a' b c).
  { apply (hni_row_induction M classic HM (fun _ => h) hns_exp_base_template hnw_exp_step f
      (fun a b c => forall a', hs_membership M a' d -> hs_membership M b d ->
        hs_membership M c d -> hnb_rel M f a' b c)).
    - exists (All (Imp (mem (Var 0) (Var 4)) (Imp (mem (Var 2) (Var 4))
        (Imp (mem (Var 3) (Var 4)) (h_relation_formula (Var 5) (Var 0) (Var 2) (Var 3)))))),
        (fun n => match n with 0 => d | _ => f end).
      split; [reflexivity|]. intros a b c. unfold hnb_eval3.
      rewrite hss_denote_all. repeat setoid_rewrite imp_law.
      setoid_rewrite (hnb_relation_formula_denote M classic).
      cbn [hs_formula_denote hs_term_denote hs_extend mem]. reflexivity.
    - exact (hni_rec_forward M d _ _ _ f Hr).
    - intros a b c Hb Hz Hbase a' Ha' Hbd Hcd.
      apply (proj2 (Hr a' b c)).
      split; [exact Ha'|]. split; [exact Hbd|]. split; [exact Hcd|].
      split; [exact Hb|]. left. split; [exact Hz|].
      apply hnw_exp_base_denote. now apply hnw_exp_base_denote in Hbase.
    - intros a b c n q Hb Hnb Hprev Hstep IH a' Ha' Hbd Hcd.
      apply (proj2 (Hr a' b c)).
      split; [exact Ha'|]. split; [exact Hbd|]. split; [exact Hcd|].
      split; [exact Hb|]. right. exists n,q. split; [exact Hnb|]. split.
      + apply IH; [exact Ha'| |].
        * exact (proj1 (proj1 Hh) b Hbd n (hss_successor_member M HM n b Hnb)).
        * exact (proj1 (proj2 (proj2 (hni_rec_range M d _ _ _ f a n q Hr Hprev)))).
      + apply (proj2 (hnw_exp_step_denote M classic h a' n q c)).
        now apply (proj1 (hnw_exp_step_denote M classic h a n q c)). }
  intros a b c a' Hrow Ha'.
  destruct (hni_rec_range M d _ _ _ f a b c Hr Hrow) as [_ [Hb [Hc _]]].
  exact (Hall a b c Hrow a' Ha' Hb Hc).
Qed.

Theorem hnw_exp_interior_of_row M (classic : h_classical) (HM : hs_model M) d h f a b c :
  hss_rank_margin M 4 d -> hnw_exp_spec M d h f -> hnb_rel M f a b c ->
  hnw_exp_interior M b c.
Proof.
  intros Hmargin Hspec Hrow.
  destruct (hnw_exp_range M d h f a b c Hspec Hrow) as [_ [Hb _]].
  exists d. split; [exact (proj1 (proj1 Hspec))|]. split; [exact Hmargin|].
  exists h,f. split; [exact Hspec|]. exact (hnw_exp_rebase M classic HM d h f Hspec a b c b Hrow Hb).
Qed.

Print Assumptions hnw_mul_spec_exists.
Print Assumptions hnw_exp_spec_exists.
Print Assumptions hnw_mul_agreement.
Print Assumptions hnw_exp_agreement.
Print Assumptions hnw_mul_reconstruct.
Print Assumptions hnw_exp_reconstruct.
Print Assumptions hnw_mul_nat_output.
Print Assumptions hnw_mul_output_zero_iff.
Print Assumptions hnw_mul_left_bound.
Print Assumptions hnw_mul_right_bound.
Print Assumptions hnw_exp_output.
Print Assumptions hnw_mul_interior_nonzero_in_graph.
Print Assumptions hnw_exp_interior_in_graph.
Print Assumptions hnw_exp_rebase.
Print Assumptions hnw_exp_interior_of_row.
