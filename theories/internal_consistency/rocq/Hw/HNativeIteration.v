(** Native bounded natural iteration.  Base and transition predicates retain
    arbitrary first-order parameters; no operation is assumed total. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HNativeHierarchy HNativeOrdinals HNativeRankWindows HNativeBoundedGraphs
  HNativePositiveRecursion.
Import ListNotations.
Unset Implicit Arguments.

Definition hni_step_value M rho base step f a b c := hss_nat M b /\
  ((hss_empty M b /\ hnb_eval2 M rho base a c) \/
   exists n q, hss_successor M n b /\ hnb_rel M f a n q /\ hnb_eval4 M rho step a n q c).
Definition hni_forward M rho base step f := forall a b c,
  hnb_rel M f a b c -> hni_step_value M rho base step f a b c.
Definition hni_rec M d rho base step f := forall a b c,
  hnb_rel M f a b c <-> hs_membership M a d /\ hs_membership M b d /\
    hs_membership M c d /\ hni_step_value M rho base step f a b c.
Definition hni_base_functional M rho base := forall a c c',
  hnb_eval2 M rho base a c -> hnb_eval2 M rho base a c' -> hs_equality M c c'.
Definition hni_step_functional M rho step := forall a n q c c',
  hnb_eval4 M rho step a n q c -> hnb_eval4 M rho step a n q c' -> hs_equality M c c'.

(** Free slots are graph, left parameter, index, output, then parameters. *)
Definition hni_operator base step :=
  And (instantiate1 h_nat_template (Var 2))
    (Or (And (empty (Var 2)) (hnb_embed base [Var 1;Var 3] 4))
      (Ex (Ex (And (successor (Var 1) (Var 4))
        (And (h_relation_formula (Var 2) (Var 3) (Var 1) (Var 0))
          (hnb_embed step [Var 3;Var 1;Var 0;Var 5] 6)))))).

Theorem hni_operator_language base step :
  formula_wf TH base = true -> formula_wf TH step = true ->
  formula_wf TH (hni_operator base step) = true.
Proof.
  intros Hb Hs. cbn [hni_operator formula_wf And Or Ex empty successor].
  rewrite h_relation_language by reflexivity.
  rewrite !hnb_embed_language; try reflexivity; try assumption; repeat constructor.
Qed.

Local Opaque h_relation_formula.

Theorem hni_operator_denote M (classic : h_classical) rho base step :
  hs_formula_denote M rho (hni_operator base step) <->
  hni_step_value M (fun n => rho (4+n)) base step (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold hni_operator, hni_step_value.
  rewrite (hss_denote_and M classic), hss_instantiate1_denote,
    (hss_nat_template_denote M classic).
  repeat first [progress setoid_rewrite (hnb_relation_formula_denote M classic)
    |progress setoid_rewrite hnb_embed2_denote
    |progress setoid_rewrite hnb_embed4_denote
    |progress setoid_rewrite (hss_successor_denote M classic)
    |progress setoid_rewrite hss_empty_denote
    |progress setoid_rewrite (hss_denote_or M classic)
    |progress setoid_rewrite (hss_denote_ex M classic)
    |progress setoid_rewrite (hss_denote_and M classic)].
  cbn [slots1 hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hni_operator_eval M (classic : h_classical) rho base step f a b c :
  hnb_eval4 M rho (hni_operator base step) f a b c <->
  hni_step_value M rho base step f a b c.
Proof. unfold hnb_eval4. rewrite (hni_operator_denote M classic). reflexivity. Qed.

Theorem hni_operator_monotone M (classic : h_classical) d rho base step :
  hnp_monotone M d rho (hni_operator base step).
Proof.
  intros f g _ _ Hsub a b c. rewrite !(hni_operator_eval M classic).
  intros [Hb [Hbase|[n [q [Hsucc [Hrow Hstep]]]]]]; split; [exact Hb| |exact Hb|].
  - now left.
  - right. exists n,q. split; [exact Hsucc|]. split; [|exact Hstep].
    exact (hnb_rel_mono M f g a n q Hsub Hrow).
Qed.

Theorem hni_exists M (classic : h_classical) (HM : hs_model M) d rho base step :
  hss_transitive M d -> hss_rank_margin M 4 d ->
  formula_wf TH base = true -> formula_wf TH step = true ->
  exists f, hnb_no_junk M d f /\ hni_rec M d rho base step f.
Proof.
  intros Hd Hmargin Hb Hs.
  destruct (hnp_fixed_point_margin M classic HM d rho (hni_operator base step)
    Hd Hmargin (hni_operator_language base step Hb Hs)
    (hni_operator_monotone M classic d rho base step)) as [f [Hnj [Hrec _]]].
  exists f. split; [exact Hnj|]. intros a b c.
  rewrite (Hrec a b c), (hni_operator_eval M classic). reflexivity.
Qed.

Theorem hni_rec_forward M d rho base step f : hni_rec M d rho base step f ->
  hni_forward M rho base step f.
Proof. intros H a b c Hr. exact (proj2 (proj2 (proj2 (proj1 (H a b c) Hr)))). Qed.

Theorem hni_rec_range M d rho base step f a b c :
  hni_rec M d rho base step f -> hnb_rel M f a b c ->
  hs_membership M a d /\ hs_membership M b d /\ hs_membership M c d /\ hss_nat M b.
Proof.
  intros H Hr. destruct (proj1 (H a b c) Hr) as [Ha [Hb [Hc [Hnat _]]]]. auto.
Qed.

Theorem hni_predecessor_unique M (classic : h_classical) (HM : hs_model M) a c b :
  hss_transitive M a -> hss_successor M a b -> hss_successor M c b -> hs_equality M a c.
Proof.
  intros Ha Hab Hcb.
  destruct (proj1 (Hcb a) (hss_successor_member M HM a b Hab)) as [E|Hac]; [exact E|].
  destruct (proj1 (Hab c) (hss_successor_member M HM c b Hcb)) as [E|Hca].
  - now apply hs_model_symmetric.
  - exfalso. exact (hn_no_self_membership M classic HM a (Ha c Hca a Hac)).
Qed.

Theorem hni_zero_iff M (classic : h_classical) (HM : hs_model M) d rho base step f a b c :
  hni_rec M d rho base step f -> hss_empty M b ->
  (hnb_rel M f a b c <-> hs_membership M a d /\ hs_membership M b d /\
    hs_membership M c d /\ hss_nat M b /\ hnb_eval2 M rho base a c).
Proof.
  intros Hrec Hempty. rewrite (Hrec a b c). unfold hni_step_value.
  split.
  - intros [Ha [Hb [Hc [Hnat [Hz|[n [q [Hnb _]]]]]]]].
    + tauto.
    + exfalso. exact (Hempty n (hss_successor_member M HM n b Hnb)).
  - intros [Ha [Hb [Hc [Hnat Hbase]]]].
    split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|].
    split; [exact Hnat|]. left. auto.
Qed.

Theorem hni_successor_iff M (classic : h_classical) (HM : hs_model M)
    d rho base step f a n b c :
  hni_rec M d rho base step f -> hss_nat M n -> hss_successor M n b ->
  (hnb_rel M f a b c <-> hs_membership M a d /\ hs_membership M b d /\
    hs_membership M c d /\ exists q,
      hnb_rel M f a n q /\ hnb_eval4 M rho step a n q c).
Proof.
  intros Hrec Hnat Hsucc. rewrite (Hrec a b c). unfold hni_step_value. split.
  - intros [Ha [Hb [Hc [_ [[Hempty _]|[m [q [Hmb [Hrow Hstep]]]]]]]]].
    + exfalso. exact (Hempty n (hss_successor_member M HM n b Hsucc)).
    + pose proof (hni_predecessor_unique M classic HM n m b (proj1 (proj1 Hnat))
        Hsucc Hmb) as E. repeat split; auto. exists q. split.
      * eapply hnb_rel_proper; [exact classic|exact HM| | | |exact Hrow].
        -- apply hs_model_reflexive. exact HM.
        -- now apply hs_model_symmetric.
        -- apply hs_model_reflexive. exact HM.
      * apply (proj2 (hnb_eval4_proper M classic HM rho step a a n m q q c c
          (hs_model_reflexive M HM a) E (hs_model_reflexive M HM q)
          (hs_model_reflexive M HM c))). exact Hstep.
  - intros [Ha [Hb [Hc [q [Hrow Hstep]]]]].
    split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|]. split.
    + exact (hss_nat_successor M classic HM n b Hnat Hsucc).
    + right. exists n,q. auto.
Qed.

Definition hni_agreement_template : formula :=
  Imp h_nat_template
    (All (All (All
      (Imp (h_relation_formula (Var 4) (Var 2) (Var 3) (Var 1))
        (Imp (h_relation_formula (Var 5) (Var 2) (Var 3) (Var 0))
          (Eq (Var 1) (Var 0))))))).

Definition hni_inclusion_template : formula :=
  All (All (Imp (h_relation_formula (Var 3) (Var 1) (Var 2) (Var 0))
    (h_relation_formula (Var 4) (Var 1) (Var 2) (Var 0)))).

Theorem hni_agreement_language : formula_wf TH hni_agreement_template = true.
Proof. reflexivity. Qed.
Theorem hni_inclusion_language : formula_wf TH hni_inclusion_template = true.
Proof. reflexivity. Qed.

Theorem hni_agreement_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hni_agreement_template <->
  (hss_nat M (rho 0) -> forall a c c',
    hnb_rel M (rho 1) a (rho 0) c -> hnb_rel M (rho 2) a (rho 0) c' ->
    hs_equality M c c').
Proof.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  unfold hni_agreement_template.
  rewrite hss_denote_imp, (hss_nat_template_denote M classic).
  repeat first [progress setoid_rewrite (hnb_relation_formula_denote M classic)
    |progress setoid_rewrite all_law
    |progress setoid_rewrite imp_law
    |progress setoid_rewrite hss_denote_eq].
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hni_inclusion_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hni_inclusion_template <->
  (forall a c, hnb_rel M (rho 1) a (rho 0) c -> hnb_rel M (rho 2) a (rho 0) c).
Proof.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  unfold hni_inclusion_template.
  repeat first [progress setoid_rewrite (hnb_relation_formula_denote M classic)
    |progress setoid_rewrite all_law
    |progress setoid_rewrite imp_law].
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hni_agreement_between M (classic : h_classical) (HM : hs_model M)
    rho base step rho' base' step' f g :
  (forall a c c', hnb_eval2 M rho base a c -> hnb_eval2 M rho' base' a c' ->
    hs_equality M c c') ->
  (forall a n q c c', hnb_eval4 M rho step a n q c -> hnb_eval4 M rho' step' a n q c' ->
    hs_equality M c c') ->
  hni_forward M rho base step f -> hni_forward M rho' base' step' g ->
  forall a b c c', hnb_rel M f a b c -> hnb_rel M g a b c' -> hs_equality M c c'.
Proof.
  intros Hbase Hstep Hf Hg.
  assert (Hall : forall b, hss_nat M b -> forall a c c',
    hnb_rel M f a b c -> hnb_rel M g a b c' -> hs_equality M c c').
  { apply (hn_definable_induction M classic HM
      (fun b => hss_nat M b -> forall a c c',
        hnb_rel M f a b c -> hnb_rel M g a b c' -> hs_equality M c c')).
    - exists hni_agreement_template, (fun n => match n with 0 => f | _ => g end).
      split; [exact hni_agreement_language|]. intro b.
      rewrite (hni_agreement_denote M classic). reflexivity.
    - intros b IH Hb a c c' Hfc Hgc.
      destruct (Hf a b c Hfc) as [_ [Hfz|[n [q [Hnb [Hfq Hfs]]]]]];
      destruct (Hg a b c' Hgc) as [_ [Hgz|[m [r [Hmb [Hgr Hgs]]]]]].
      + exact (Hbase a c c' (proj2 Hfz) (proj2 Hgz)).
      + exfalso. exact (proj1 Hfz m (hss_successor_member M HM m b Hmb)).
      + exfalso. exact (proj1 Hgz n (hss_successor_member M HM n b Hnb)).
      + pose proof (hss_successor_member M HM n b Hnb) as Hnmem.
        pose proof (hss_nat_member M classic HM b n Hb Hnmem) as Hn.
        pose proof (hni_predecessor_unique M classic HM n m b (proj1 (proj1 Hn))
          Hnb Hmb) as Enm.
        assert (Hgnr : hnb_rel M g a n r).
        { eapply hnb_rel_proper; [exact classic|exact HM| | | |exact Hgr].
          - apply hs_model_reflexive. exact HM.
          - now apply hs_model_symmetric.
          - apply hs_model_reflexive. exact HM. }
        pose proof (IH n Hnmem Hn a q r Hfq Hgnr) as Eqr.
        apply (Hstep a n q c c' Hfs).
        apply (proj2 (hnb_eval4_proper M classic HM rho' step' a a n m q r c' c'
          (hs_model_reflexive M HM a) Enm Eqr (hs_model_reflexive M HM c'))).
        exact Hgs. }
  intros a b c c' Hfc Hgc. apply (Hall b (proj1 (Hf a b c Hfc)) a c c' Hfc Hgc).
Qed.

Theorem hni_agreement M (classic : h_classical) (HM : hs_model M)
    rho base step f g :
  hni_base_functional M rho base -> hni_step_functional M rho step ->
  hni_forward M rho base step f -> hni_forward M rho base step g ->
  forall a b c c', hnb_rel M f a b c -> hnb_rel M g a b c' -> hs_equality M c c'.
Proof. exact (hni_agreement_between M classic HM rho base step rho base step f g). Qed.

Theorem hni_functional M (classic : h_classical) (HM : hs_model M)
    d rho base step f :
  hni_base_functional M rho base -> hni_step_functional M rho step ->
  hni_rec M d rho base step f ->
  forall a b c c', hnb_rel M f a b c -> hnb_rel M f a b c' -> hs_equality M c c'.
Proof.
  intros Hb Hs Hr. exact (hni_agreement M classic HM rho base step f f Hb Hs
    (hni_rec_forward M d rho base step f Hr) (hni_rec_forward M d rho base step f Hr)).
Qed.

Theorem hni_rec_inclusion_between M (classic : h_classical) (HM : hs_model M)
    d e rho base step rho' base' step' f g :
  (forall a c, hnb_eval2 M rho base a c -> hnb_eval2 M rho' base' a c) ->
  (forall a n q c, hnb_eval4 M rho step a n q c -> hnb_eval4 M rho' step' a n q c) ->
  hss_subset M d e -> hni_rec M d rho base step f -> hni_rec M e rho' base' step' g ->
  forall a b c, hnb_rel M f a b c -> hnb_rel M g a b c.
Proof.
  intros HB HS Hde Hf Hg.
  assert (Hall : forall b a c, hnb_rel M f a b c -> hnb_rel M g a b c).
  { apply (hn_definable_induction M classic HM
      (fun b => forall a c, hnb_rel M f a b c -> hnb_rel M g a b c)).
    - exists hni_inclusion_template, (fun n => match n with 0 => f | _ => g end).
      split; [exact hni_inclusion_language|]. intro b.
      rewrite (hni_inclusion_denote M classic). reflexivity.
    - intros b IH a c Hrow. apply (proj2 (Hg a b c)).
      destruct (proj1 (Hf a b c) Hrow) as [Ha [Hb [Hc [Hnat Hvalue]]]].
      split; [now apply Hde|]. split; [now apply Hde|]. split; [now apply Hde|].
      split; [exact Hnat|]. destruct Hvalue as [Hz|[n [q [Hnb [Hfq Hstep]]]]].
      + left. split; [exact (proj1 Hz)|]. now apply HB, (proj2 Hz).
      + right. exists n,q. split; [exact Hnb|]. split; [|now apply HS].
        exact (IH n (hss_successor_member M HM n b Hnb) a q Hfq). }
  intros a b c. apply Hall.
Qed.

Theorem hni_rec_inclusion M (classic : h_classical) (HM : hs_model M)
    d e rho base step f g :
  hss_subset M d e -> hni_rec M d rho base step f -> hni_rec M e rho base step g ->
  forall a b c, hnb_rel M f a b c -> hnb_rel M g a b c.
Proof.
  exact (hni_rec_inclusion_between M classic HM d e rho base step rho base step f g
    (fun a c H => H) (fun a n q c H => H)).
Qed.

Theorem hni_graph_inclusion_between M (classic : h_classical) (HM : hs_model M)
    d e rho base step rho' base' step' f g :
  (forall a c, hnb_eval2 M rho base a c -> hnb_eval2 M rho' base' a c) ->
  (forall a n q c, hnb_eval4 M rho step a n q c -> hnb_eval4 M rho' step' a n q c) ->
  hss_subset M d e -> hnb_no_junk M d f ->
  hni_rec M d rho base step f -> hni_rec M e rho' base' step' g -> hss_subset M f g.
Proof.
  intros HB HS Hde Hnf Hf Hg. apply (hnb_graph_subset M classic HM d f g Hnf).
  exact (hni_rec_inclusion_between M classic HM d e rho base step rho' base' step' f g
    HB HS Hde Hf Hg).
Qed.

Theorem hni_graph_inclusion M (classic : h_classical) (HM : hs_model M)
    d e rho base step f g :
  hss_subset M d e -> hnb_no_junk M d f ->
  hni_rec M d rho base step f -> hni_rec M e rho base step g -> hss_subset M f g.
Proof.
  intros Hde Hnf Hf Hg. apply (hnb_graph_subset M classic HM d f g Hnf).
  exact (hni_rec_inclusion M classic HM d e rho base step f g Hde Hf Hg).
Qed.

Theorem hni_graph_unique M (classic : h_classical) (HM : hs_model M)
    d rho base step f g : hnb_no_junk M d f -> hnb_no_junk M d g ->
  hni_rec M d rho base step f -> hni_rec M d rho base step g -> hs_equality M f g.
Proof.
  intros Hnf Hng Hf Hg. apply (hnb_graph_extensionality M classic HM d f g Hnf Hng).
  intros a b c. split.
  - exact (hni_rec_inclusion M classic HM d d rho base step f g (fun x H => H) Hf Hg a b c).
  - exact (hni_rec_inclusion M classic HM d d rho base step g f (fun x H => H) Hg Hf a b c).
Qed.

Print Assumptions hni_exists.
Print Assumptions hni_zero_iff.
Print Assumptions hni_successor_iff.
Print Assumptions hni_agreement.
Print Assumptions hni_agreement_between.
Print Assumptions hni_functional.
Print Assumptions hni_graph_inclusion.
Print Assumptions hni_graph_inclusion_between.
Print Assumptions hni_graph_unique.
