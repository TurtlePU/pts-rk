(** Greatest bounded fixed points of displayed positive first-order operators.
    The union of all good graphs is formed by one Separation instance: the
    candidate graph is an individual first-order existential witness. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HNativeRankWindows HNativeBoundedGraphs.
Import ListNotations.
Unset Implicit Arguments.

Definition hnp_good M d rho op f := hnb_no_junk M d f /\
  forall a b c, hnb_rel M f a b c -> hnb_eval4 M rho op f a b c.
Definition hnp_monotone M d rho op := forall f g,
  hnb_no_junk M d f -> hnb_no_junk M d g -> hss_subset M f g ->
  forall a b c, hnb_eval4 M rho op f a b c -> hnb_eval4 M rho op g a b c.
Definition hnp_fixed M d rho op f := forall a b c,
  hnb_rel M f a b c <-> hs_membership M a d /\ hs_membership M b d /\
    hs_membership M c d /\ hnb_eval4 M rho op f a b c.

(** Free slots are graph, domain, followed by the operator parameters. *)
Definition hnp_good_template op :=
  And (h_graph_no_junk_formula (Var 1) (Var 0))
    (All (All (All
      (Imp (h_relation_formula (Var 3) (Var 2) (Var 1) (Var 0))
        (hnb_embed op [Var 3;Var 2;Var 1;Var 0] 5))))).

(** Free slots are the three coordinates, domain, and parameters. *)
Definition hnp_sup_template op :=
  Ex (And (hnb_embed (hnp_good_template op) [Var 0;Var 4] 5)
    (h_relation_formula (Var 0) (Var 1) (Var 2) (Var 3))).

Definition hnp_image_template op :=
  hnb_embed op [Var 3;Var 0;Var 1;Var 2] 4.

Theorem hnp_good_language op : formula_wf TH op = true ->
  formula_wf TH (hnp_good_template op) = true.
Proof.
  intro H. cbn [hnp_good_template formula_wf And].
  rewrite h_graph_no_junk_language, h_relation_language by reflexivity.
  rewrite hnb_embed_language; [reflexivity|exact H|repeat constructor].
Qed.

Theorem hnp_sup_language op : formula_wf TH op = true ->
  formula_wf TH (hnp_sup_template op) = true.
Proof.
  intro H. cbn [hnp_sup_template formula_wf And Ex].
  rewrite h_relation_language by reflexivity.
  rewrite hnb_embed_language; [reflexivity|now apply hnp_good_language|repeat constructor].
Qed.

Theorem hnp_image_language op : formula_wf TH op = true ->
  formula_wf TH (hnp_image_template op) = true.
Proof. intro H. apply hnb_embed_language; [exact H|repeat constructor]. Qed.

Local Opaque h_graph_no_junk_formula h_relation_formula.

Theorem hnp_good_denote M (classic : h_classical) rho op :
  hs_formula_denote M rho (hnp_good_template op) <->
  hnp_good M (rho 1) (fun n => rho (2+n)) op (rho 0).
Proof.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  unfold hnp_good_template, hnp_good.
  rewrite (hss_denote_and M classic), (hnb_no_junk_formula_denote M classic).
  repeat first [progress setoid_rewrite (hnb_relation_formula_denote M classic)
    |progress setoid_rewrite hnb_embed4_denote
    |progress setoid_rewrite all_law
    |progress setoid_rewrite imp_law].
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hnp_sup_denote M (classic : h_classical) rho op :
  hs_formula_denote M rho (hnp_sup_template op) <->
  exists f, hnp_good M (rho 3) (fun n => rho (4+n)) op f /\
    hnb_rel M f (rho 0) (rho 1) (rho 2).
Proof.
  unfold hnp_sup_template. rewrite (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite hnb_embed_denote.
  setoid_rewrite (hnp_good_denote M classic).
  setoid_rewrite (hnb_relation_formula_denote M classic).
  cbn [hnb_slots hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hnp_sup_eval M (classic : h_classical) rho op d a b c :
  hnb_eval3 M (hs_extend M d rho) (hnp_sup_template op) a b c <->
  exists f, hnp_good M d rho op f /\ hnb_rel M f a b c.
Proof. unfold hnb_eval3. rewrite (hnp_sup_denote M classic). reflexivity. Qed.

Theorem hnp_image_eval M rho op f a b c :
  hnb_eval3 M (hs_extend M f rho) (hnp_image_template op) a b c <->
  hnb_eval4 M rho op f a b c.
Proof.
  unfold hnb_eval3, hnp_image_template. rewrite hnb_embed4_denote. reflexivity.
Qed.

Theorem hnp_fixed_point M (classic : h_classical) (HM : hs_model M)
    d p q r s rho op :
  hss_transitive M d -> hss_pow M d p -> hss_pow M p q -> hss_pow M q r ->
  hss_pow M r s -> formula_wf TH op = true -> hnp_monotone M d rho op ->
  exists f, hnb_no_junk M d f /\ hss_subset M f s /\ hnp_fixed M d rho op f /\
    forall g, hnp_good M d rho op g -> hss_subset M g f.
Proof.
  intros Hd Hp Hq Hr Hs Hop Hmono.
  destruct (hnb_graph_comprehension M classic HM d p q r s (hs_extend M d rho)
    (hnp_sup_template op) Hd Hp Hq Hr Hs (hnp_sup_language op Hop))
    as [f [Hnf [Hfs Hrepr]]].
  assert (Hmax : forall a b c, hnb_rel M f a b c <->
    exists g, hnp_good M d rho op g /\ hnb_rel M g a b c).
  { intros a b c. rewrite (Hrepr a b c), (hnp_sup_eval M classic). split; [tauto|].
    intros [g [Hg Hrow]].
    pose proof (hnb_no_junk_range M classic HM d g a b c (proj1 Hg) Hrow)
      as [Ha [Hb Hc]]. repeat split; auto. exists g. auto. }
  assert (Hsub : forall g, hnp_good M d rho op g -> hss_subset M g f).
  { intros g Hg. apply (hnb_graph_subset M classic HM d g f (proj1 Hg)).
    intros a b c Hrow. apply (proj2 (Hmax a b c)). exists g. auto. }
  assert (Hgood : hnp_good M d rho op f).
  { split; [exact Hnf|]. intros a b c Hrow.
    destruct (proj1 (Hmax a b c) Hrow) as [g [Hg Hgrow]].
    exact (Hmono g f (proj1 Hg) Hnf (Hsub g Hg) a b c (proj2 Hg a b c Hgrow)). }
  destruct (hnb_graph_comprehension M classic HM d p q r s (hs_extend M f rho)
    (hnp_image_template op) Hd Hp Hq Hr Hs (hnp_image_language op Hop))
    as [g [Hng [_ Hg]]].
  assert (Himage : forall a b c, hnb_rel M g a b c <->
    hs_membership M a d /\ hs_membership M b d /\ hs_membership M c d /\
      hnb_eval4 M rho op f a b c).
  { intros a b c. rewrite (Hg a b c), hnp_image_eval. reflexivity. }
  assert (Hfg : hss_subset M f g).
  { apply (hnb_graph_subset M classic HM d f g Hnf). intros a b c Hrow.
    apply (proj2 (Himage a b c)).
    pose proof (hnb_no_junk_range M classic HM d f a b c Hnf Hrow) as [Ha [Hb Hc]].
    repeat split; auto. exact (proj2 Hgood a b c Hrow). }
  assert (Hgg : hnp_good M d rho op g).
  { split; [exact Hng|]. intros a b c Hrow.
    destruct (proj1 (Himage a b c) Hrow) as [_ [_ [_ Hvalue]]].
    exact (Hmono f g Hnf Hng Hfg a b c Hvalue). }
  exists f. split; [exact Hnf|]. split; [exact Hfs|]. split; [|exact Hsub].
  intros a b c. split.
  - intro Hrow. pose proof (hnb_no_junk_range M classic HM d f a b c Hnf Hrow)
      as [Ha [Hb Hc]]. repeat split; auto. exact (proj2 Hgood a b c Hrow).
  - intro Hvalue. apply (hnb_rel_mono M g f a b c (Hsub g Hgg)).
    exact (proj2 (Himage a b c) Hvalue).
Qed.

Theorem hnp_fixed_point_margin M (classic : h_classical) (HM : hs_model M) d rho op :
  hss_transitive M d -> hss_rank_margin M 4 d -> formula_wf TH op = true ->
  hnp_monotone M d rho op ->
  exists f, hnb_no_junk M d f /\ hnp_fixed M d rho op f /\
    forall g, hnp_good M d rho op g -> hss_subset M g f.
Proof.
  intros Hd Hmargin Hop Hmono.
  destruct (hn_four_powersets M classic HM d Hmargin)
    as [p [q [r [s [Hp [Hq [Hr Hs]]]]]]].
  destruct (hnp_fixed_point M classic HM d p q r s rho op Hd Hp Hq Hr Hs Hop Hmono)
    as [f [Hnf [_ Hrest]]]. exists f. auto.
Qed.

Print Assumptions hnp_fixed_point.
Print Assumptions hnp_fixed_point_margin.
