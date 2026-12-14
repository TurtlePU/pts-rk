(** Cardinal successor cancellation and order on the actual rank core.
    All altered functions below are sets constructed from displayed H
    formulas. No enumeration of internally finite sets or Choice is used. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HSetSemantics HSetoidSemantics
  HSetoidFacts HSetoidRankCore HSetoidFiniteRank HSetoidCardinalSets
  HSetoidCardinalRelations HSetoidCardinalEquivalence HSetoidFiniteSets
  HSetoidFiniteImages HSetoidFinitePowerset HSetoidDefinableGraphs
  HSetoidCardinalOperations HSetoidCardinalBijections
  HNativeLaws.
Unset Implicit Arguments.

Record hcs_injection M f a b : Prop := {
  hci_function : hcs_function M f a b;
  hci_injective : forall x y z,
    hcs_edge M f x z -> hcs_edge M f y z -> hs_equality M x y
}.

Definition hcs_cancel_map_template :=
  Or (hcs_edge_formula (Var 2) (Var 0) (Var 1))
    (And (hcs_edge_formula (Var 2) (Var 0) (Var 4))
      (hcs_edge_formula (Var 2) (Var 3) (Var 1))).

Theorem hcs_cancel_map_language : formula_wf TH hcs_cancel_map_template = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hcs_cancel_map_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_cancel_map_template <->
  hcs_edge M (rho 2) (rho 0) (rho 1) \/
    (hcs_edge M (rho 2) (rho 0) (rho 4) /\ hcs_edge M (rho 2) (rho 3) (rho 1)).
Proof.
  unfold hcs_cancel_map_template. rewrite (hss_denote_or M classic),
    (hss_denote_and M classic). repeat rewrite (hcs_edge_formula_denote M classic).
  reflexivity.
Qed.


Local Lemma hco_mem_transport M (classic : h_classical) (HM : hs_model M) x y a :
  hs_equality M x y -> hs_membership M x a -> hs_membership M y a.
Proof.
  intros E H. exact (proj1 (hs_model_membership_congruent M classic HM x y a a E
    (hs_model_reflexive M HM a)) H).
Qed.

Local Lemma hco_edge_transport M (classic : h_classical) (HM : hs_model M) f x x' y y' :
  hs_equality M x x' -> hs_equality M y y' -> hcs_edge M f x y -> hcs_edge M f x' y'.
Proof. exact (hcs_edge_transport M classic HM f x x' y y'). Qed.

Theorem hcs_fresh_adjoin_cancel M (classic : h_classical) (HM : hs_model M) a b u v s t :
  hss_rank_core M a -> hss_rank_core M b ->
  ~ hs_membership M u a -> ~ hs_membership M v b ->
  hcs_adjoin M a u s -> hcs_adjoin M b v t ->
  hcs_equinumerous M s t -> hcs_equinumerous M a b.
Proof.
  intros Ha Hb Hua Hvb Hs Ht [f Hbij].
  pose proof (hcb_function M f s t Hbij) as Hf.
  assert (Hus : hs_membership M u s).
  { apply (proj2 (Hs u)). right. apply hs_model_reflexive, HM. }
  assert (Hvt : hs_membership M v t).
  { apply (proj2 (Ht v)). right. apply hs_model_reflexive, HM. }
  pose (rho := fun n => match n with 0 => f | 1 => u | _ => v end).
  assert (E : forall x y, hcs_relation_denote M rho hcs_cancel_map_template x y <->
    hcs_edge M f x y \/ (hcs_edge M f x v /\ hcs_edge M f u y)).
  { intros x y. unfold hcs_relation_denote. rewrite (hcs_cancel_map_denote M classic). reflexivity. }
  apply (hcs_definable_bijection M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM rho
    hcs_cancel_map_template a b hcs_cancel_map_language Ha Hb).
  - intros x Hx.
    destruct (hcf_total M f s t Hf x ((proj2 (Hs x)) (or_introl Hx))) as [y [Hy Hxy]].
    destruct (proj1 (Ht y) Hy) as [Hyb|Eyv].
    + exists y. split; [exact Hyb|]. apply (proj2 (E x y)). now left.
    + assert (Hxv : hcs_edge M f x v).
      { exact (hco_edge_transport M classic HM f x x y v (hs_model_reflexive M HM x) Eyv Hxy). }
      destruct (hcf_total M f s t Hf u Hus) as [z [Hz Huz]].
      destruct (proj1 (Ht z) Hz) as [Hzb|Ezv].
      * exists z. split; [exact Hzb|]. apply (proj2 (E x z)). right. auto.
      * exfalso. apply Hua. apply (hco_mem_transport M classic HM x u a); [|exact Hx].
        apply (hcb_injective M f s t Hbij x u v Hxv).
        exact (hco_edge_transport M classic HM f u u z v (hs_model_reflexive M HM u) Ezv Huz).
  - intros x y z Hx Hy Hz Rxy Rxz. apply E in Rxy. apply E in Rxz.
    destruct Rxy as [Hxy|[Hxv Huy]]; destruct Rxz as [Hxz|[Hxv' Huz]].
    + exact (hcf_functional M f s t Hf x y z Hxy Hxz).
    + exfalso. apply Hvb. apply (hco_mem_transport M classic HM y v b); [|exact Hy].
      exact (hcf_functional M f s t Hf x y v Hxy Hxv').
    + exfalso. apply Hvb. apply (hco_mem_transport M classic HM z v b); [|exact Hz].
      exact (hcf_functional M f s t Hf x z v Hxz Hxv).
    + exact (hcf_functional M f s t Hf u y z Huy Huz).
  - intros x y z Hx Hy Hz Rxz Ryz. apply E in Rxz. apply E in Ryz.
    destruct Rxz as [Hxz|[Hxv Huz]]; destruct Ryz as [Hyz|[Hyv Huz']].
    + exact (hcb_injective M f s t Hbij x y z Hxz Hyz).
    + exfalso. apply Hua. apply (hco_mem_transport M classic HM x u a); [|exact Hx].
      exact (hcb_injective M f s t Hbij x u z Hxz Huz').
    + exfalso. apply Hua. apply (hco_mem_transport M classic HM y u a); [|exact Hy].
      exact (hcb_injective M f s t Hbij y u z Hyz Huz).
    + exact (hcb_injective M f s t Hbij x y v Hxv Hyv).
  - intros y Hy.
    destruct (hcb_surjective M f s t Hbij y ((proj2 (Ht y)) (or_introl Hy)))
      as [x [Hx Hxy]].
    destruct (proj1 (Hs x) Hx) as [Hxa|Exu].
    + exists x. split; [exact Hxa|]. apply (proj2 (E x y)). now left.
    + assert (Huy : hcs_edge M f u y).
      { exact (hco_edge_transport M classic HM f x u y y Exu (hs_model_reflexive M HM y) Hxy). }
      destruct (hcb_surjective M f s t Hbij v Hvt) as [z [Hz Hzv]].
      destruct (proj1 (Hs z) Hz) as [Hza|Ezu].
      * exists z. split; [exact Hza|]. apply (proj2 (E z y)). right. auto.
      * exfalso. apply Hvb. apply (hco_mem_transport M classic HM y v b); [|exact Hy].
        apply (hcf_functional M f s t Hf u y v Huy).
        exact (hco_edge_transport M classic HM f z u v v Ezu (hs_model_reflexive M HM v) Hzv).
Qed.

Theorem hcs_successor_nonzero M (HM : hs_model M) a b :
  hcs_successor M a b -> ~ hss_empty M b.
Proof.
  intros [s [Hs Hequi]] Hb.
  pose proof (proj2 (hcs_equinumerous_empty M s b Hequi) Hb) as Hs0.
  apply (Hs0 a), (proj2 (Hs a)). right. apply hs_model_reflexive, HM.
Qed.

Theorem hcs_successor_cardinal_nonzero M (HM : hs_model M) a b z :
  hcs_successor M a b -> hss_empty M z -> ~ hcs_equinumerous M b z.
Proof.
  intros Hsucc Hz Hbz. apply (hcs_successor_nonzero M HM a b Hsucc).
  exact (proj2 (hcs_equinumerous_empty M b z Hbz) Hz).
Qed.

Theorem hcs_successor_injective M (classic : h_classical) (HM : hs_model M) a b c d :
  hss_rank_core M a -> hss_rank_core M b ->
  hss_rank_core M c -> hss_rank_core M d ->
  hcs_successor M a c -> hcs_successor M b d ->
  hcs_equinumerous M c d -> hcs_equinumerous M a b.
Proof.
  intros Ha Hb Hc Hd [s [Hs Hsc]] [t [Ht Htd]] Hcd.
  pose proof (hcs_adjoin_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a a s Ha Ha Hs) as Hscore.
  pose proof (hcs_adjoin_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM b b t Hb Hb Ht) as Htcore.
  apply (hcs_fresh_adjoin_cancel M classic HM a b a b s t Ha Hb).
  - exact (hcs_core_no_self M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) (hn_regularity_laws classic) HM a Ha).
  - exact (hcs_core_no_self M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) (hn_regularity_laws classic) HM b Hb).
  - exact Hs.
  - exact Ht.
  - apply (hcs_equinumerous_transitive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM s d t Hscore Htcore).
    + exact (hcs_equinumerous_transitive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM s c d Hscore Hd Hsc Hcd).
    + exact (hcs_equinumerous_symmetric M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM t d Htcore Hd Htd).
Qed.

Theorem hcs_order_iff_injection M (classic : h_classical) (HM : hs_model M) a b :
  hss_rank_core M b ->
  (hcs_order M a b <-> exists f, hcs_injection M f a b).
Proof.
  intro Hb. split.
  - intros [c [Hcb [f Hbij]]]. exists f. constructor.
    + constructor.
      * intros t Ht. destruct (hcf_typed M f a c (hcb_function M f a c Hbij) t Ht)
          as [x [y [Hx [Hy Hop]]]]. exists x,y. auto.
      * intros x Hx. destruct (hcf_total M f a c (hcb_function M f a c Hbij) x Hx)
          as [y [Hy Hxy]]. exists y. auto.
      * exact (hcf_functional M f a c (hcb_function M f a c Hbij)).
    + exact (hcb_injective M f a c Hbij).
  - intros [f Hinj]. pose proof (hci_function M f a b Hinj) as Hf.
    destruct (hcs_image_core_exists M classic HM f a b a Hb Hf) as [c [Hc Himage]].
    exists c. split.
    + intros y Hy. apply Himage in Hy as [x [Hx Hxy]].
      exact (proj2 (hcs_function_edge_types M classic HM f a b x y Hf Hxy)).
    + exists f. constructor.
      * constructor.
        -- intros t Ht. destruct (hcf_typed M f a b Hf t Ht) as [x [y [Hx [Hy Hop]]]].
           exists x,y. split; [exact Hx|]. split; [|exact Hop].
           apply (proj2 (Himage y)). exists x. split; [exact Hx|]. exists t. auto.
        -- intros x Hx. destruct (hcf_total M f a b Hf x Hx) as [y [Hy Hxy]].
           exists y. split; [|exact Hxy]. apply (proj2 (Himage y)). exists x. auto.
        -- exact (hcf_functional M f a b Hf).
      * exact (hci_injective M f a b Hinj).
      * intros y Hy. now apply (proj1 (Himage y)).
Qed.

Theorem hcs_injection_compose M (classic : h_classical) (HM : hs_model M) f g a b c :
  hss_rank_core M a -> hss_rank_core M c ->
  hcs_injection M f a b -> hcs_injection M g b c ->
  exists h, hcs_injection M h a c.
Proof.
  intros Ha Hc Hfi Hgi.
  pose proof (hci_function M f a b Hfi) as Hf.
  pose proof (hci_function M g b c Hgi) as Hg.
  destruct (hcs_composite_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM f g a b c Ha Hc Hf Hg)
    as [h [Hh Hcomp]].
  pose proof (hcs_composite_edge M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM f g h a b c
    Ha Hc Hf Hg Hcomp) as E.
  exists h. constructor.
  - constructor.
    + intros t Ht. apply Hcomp in Ht as [x [y [z [Hxy [Hyz Hop]]]]].
      destruct (hcs_function_edge_types M classic HM f a b x y Hf Hxy) as [Hx _].
      destruct (hcs_function_edge_types M classic HM g b c y z Hg Hyz) as [_ Hz].
      exists x,z. auto.
    + intros x Hx. destruct (hcf_total M f a b Hf x Hx) as [y [Hy Hxy]].
      destruct (hcf_total M g b c Hg y Hy) as [z [Hz Hyz]].
      exists z. split; [exact Hz|]. apply (proj2 (E x z)). exists y. auto.
    + intros x y z Hxy Hxz. apply E in Hxy as [u [Hxu Huy]]. apply E in Hxz as [v [Hxv Hvz]].
      pose proof (hcf_functional M f a b Hf x u v Hxu Hxv) as Euv.
      apply (hcf_functional M g b c Hg v y z); [|exact Hvz].
      exact (hco_edge_transport M classic HM g u v y y Euv (hs_model_reflexive M HM y) Huy).
  - intros x y z Hxz Hyz. apply E in Hxz as [u [Hxu Huz]]. apply E in Hyz as [v [Hyv Hvz]].
    pose proof (hci_injective M g b c Hgi u v z Huz Hvz) as Euv.
    apply (hci_injective M f a b Hfi x y v); [|exact Hyv].
    exact (hco_edge_transport M classic HM f x x u v (hs_model_reflexive M HM x) Euv Hxu).
Qed.

Theorem hcs_order_transitive M (classic : h_classical) (HM : hs_model M) a b c :
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M c ->
  hcs_order M a b -> hcs_order M b c -> hcs_order M a c.
Proof.
  intros Ha Hb Hc Hab Hbc.
  destruct (proj1 (hcs_order_iff_injection M classic HM a b Hb) Hab) as [f Hf].
  destruct (proj1 (hcs_order_iff_injection M classic HM b c Hc) Hbc) as [g Hg].
  apply (proj2 (hcs_order_iff_injection M classic HM a c Hc)).
  exact (hcs_injection_compose M classic HM f g a b c Ha Hc Hf Hg).
Qed.

Theorem hcs_equinumerous_order M a b :
  hcs_equinumerous M a b -> hcs_order M a b.
Proof. intro H. exists b. split; [intros x Hx; exact Hx|exact H]. Qed.

Theorem hcs_order_reflexive M (classic : h_classical) (HM : hs_model M) a :
  hss_rank_core M a -> hcs_order M a a.
Proof.
  intro Ha. apply (hcs_equinumerous_order M).
  exact (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a Ha).
Qed.

Theorem hcs_order_subset M (classic : h_classical) (HM : hs_model M) a b :
  hss_rank_core M a -> hss_subset M a b -> hcs_order M a b.
Proof.
  intros Ha Hab. exists a. split; [exact Hab|].
  exact (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a Ha).
Qed.

Theorem hcs_order_proper M (classic : h_classical) (HM : hs_model M) a a' b b' :
  hss_rank_core M a -> hss_rank_core M a' ->
  hss_rank_core M b -> hss_rank_core M b' ->
  hcs_equinumerous M a a' -> hcs_equinumerous M b b' ->
  (hcs_order M a b <-> hcs_order M a' b').
Proof.
  intros Ha Ha' Hb Hb' Eaa Ebb.
  pose proof (hcs_equinumerous_symmetric M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a a' Ha Ha' Eaa) as Eaa'.
  pose proof (hcs_equinumerous_symmetric M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM b b' Hb Hb' Ebb) as Ebb'.
  split; intro H.
  - apply (hcs_order_transitive M classic HM a' a b' Ha' Ha Hb').
    + now apply (hcs_equinumerous_order M).
    + apply (hcs_order_transitive M classic HM a b b' Ha Hb Hb' H). now apply (hcs_equinumerous_order M).
  - apply (hcs_order_transitive M classic HM a a' b Ha Ha' Hb).
    + now apply (hcs_equinumerous_order M).
    + apply (hcs_order_transitive M classic HM a' b' b Ha' Hb' Hb H). now apply (hcs_equinumerous_order M).
Qed.

Theorem hcs_order_zero M (classic : h_classical) (HM : hs_model M) a z :
  hss_rank_core M a -> hss_empty M z ->
  (hcs_order M a z <-> hcs_equinumerous M a z).
Proof.
  intros Ha Hz. split; [|apply (hcs_equinumerous_order M)].
  intros [c [Hcz Hac]].
  assert (Hce : hss_empty M c) by (intros x Hx; exact (Hz x (Hcz x Hx))).
  pose proof (proj2 (hcs_equinumerous_empty M a c Hac) Hce) as Hae.
  apply (hcs_equinumerous_of_equal M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a z Ha).
  apply (proj2 (hs_model_extensionality M classic HM a z)).
  intro x. split; intro Hx; exfalso; [exact (Hae x Hx)|exact (Hz x Hx)].
Qed.

Theorem hcs_order_adjoin M (classic : h_classical) (HM : hs_model M) a b u s :
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M s ->
  hcs_adjoin M b u s ->
  (hcs_order M a s <-> hcs_order M a b \/ hcs_equinumerous M a s).
Proof.
  intros Ha Hb Hscore Hjoin. split.
  - intros [c [Hcs Hac]].
    pose proof (hss_rank_core_subset_closed M classic HM c s Hscore Hcs) as Hc.
    assert (Hcase : hs_equality M c s \/ ~ hs_equality M c s) by (apply classic; tauto).
    destruct Hcase as [Ecs|Hne].
    + right. exact (proj1 (hcs_equinumerous_set_proper M classic HM a a c s
        (hs_model_reflexive M HM a) Ecs) Hac).
    + left.
      assert (Hmissing : exists z, hs_membership M z s /\ ~ hs_membership M z c).
      { apply classic. intro Hnone. apply Hne.
        apply (proj2 (hs_model_extensionality M classic HM c s)).
        intro z. split; [apply Hcs|]. intro Hz. apply classic. intro Hzc.
        apply Hnone. now exists z. }
      destruct Hmissing as [z [Hzs Hzc]].
      assert (Hucase : hs_membership M u c \/ ~ hs_membership M u c) by (apply classic; tauto).
      destruct Hucase as [Huc|Huc].
      * assert (Hzb : hs_membership M z b).
        { destruct (proj1 (Hjoin z) Hzs) as [Hzb|Ezu]; [exact Hzb|].
          exfalso. apply Hzc. apply (hco_mem_transport M classic HM u z c); [|exact Huc].
          now apply hs_model_symmetric. }
        pose proof (hss_rank_core_transitive M (hn_rank_core_laws classic) HM z b Hb Hzb) as Hzcore.
        destruct (hcs_remove_core_exists M classic HM c u Hc) as [r [Hr Hremove]].
        assert (Hru : hcs_adjoin M r u c).
        { intro x. split.
          - intro Hxc. assert (Heq : hs_equality M x u \/ ~ hs_equality M x u)
              by (apply classic; tauto). destruct Heq as [Heq|Heq]; [now right|].
            left. apply (proj2 (Hremove x)). auto.
          - intros [Hxr|Exu].
            + exact (proj1 (proj1 (Hremove x) Hxr)).
            + apply (hco_mem_transport M classic HM u x c); [|exact Huc]. now apply hs_model_symmetric. }
        assert (Hur : ~ hs_membership M u r).
        { intro Hur. exact (proj2 (proj1 (Hremove u) Hur) (hs_model_reflexive M HM u)). }
        assert (Hzr : ~ hs_membership M z r).
        { intro Hzr. exact (Hzc (proj1 (proj1 (Hremove z) Hzr))). }
        assert (Hrb : hss_subset M r b).
        { intros x Hxr. destruct (proj1 (Hremove x) Hxr) as [Hxc Hxu].
          destruct (proj1 (Hjoin x) (Hcs x Hxc)); [assumption|contradiction]. }
        destruct (hcs_adjoin_core_exists M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM r z Hr Hzcore)
          as [d [Hd Hrd]].
        exists d. split.
        -- exact (hcs_adjoin_subset M classic HM r z d b Hrd Hrb Hzb).
        -- apply (hcs_equinumerous_transitive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a c d Ha Hd Hac).
           apply (hcs_fresh_adjoin_equinumerous M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM r r u z c d
             Hc Hd Hur Hzr Hru Hrd).
           exact (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM r Hr).
      * exists c. split; [|exact Hac]. intros x Hxc.
        destruct (proj1 (Hjoin x) (Hcs x Hxc)) as [Hxb|Exu]; [exact Hxb|].
        exfalso. exact (Huc (hco_mem_transport M classic HM x u c Exu Hxc)).
  - intros [[c [Hcb Hac]]|Has].
    + exists c. split; [|exact Hac]. intros x Hxc. apply (proj2 (Hjoin x)).
      left. now apply Hcb.
    + now apply (hcs_equinumerous_order M).
Qed.

Theorem hcs_order_successor M (classic : h_classical) (HM : hs_model M) a b s :
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M s ->
  hcs_successor M b s ->
  (hcs_order M a s <-> hcs_order M a b \/ hcs_equinumerous M a s).
Proof.
  intros Ha Hb Hs [t [Hjoin Hts]].
  pose proof (hcs_adjoin_core M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM b b t Hb Hb Hjoin) as Ht.
  pose proof (hcs_equinumerous_reflexive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a Ha) as Haa.
  pose proof (hcs_order_proper M classic HM a a t s Ha Ha Ht Hs Haa Hts) as Horder.
  assert (Hcard : hcs_equinumerous M a t <-> hcs_equinumerous M a s).
  { split; intro H.
    - exact (hcs_equinumerous_transitive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a t s Ha Hs H Hts).
    - apply (hcs_equinumerous_transitive M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM a s t Ha Ht H).
      exact (hcs_equinumerous_symmetric M classic (hn_rank_core_laws classic) (hn_ordinal_trichotomy_laws classic) HM t s Ht Hs Hts). }
  rewrite <- Horder, (hcs_order_adjoin M classic HM a b b t Ha Hb Ht Hjoin), Hcard.
  reflexivity.
Qed.


Print Assumptions hcs_fresh_adjoin_cancel.
Print Assumptions hcs_successor_nonzero.
Print Assumptions hcs_successor_cardinal_nonzero.
Print Assumptions hcs_successor_injective.
Print Assumptions hcs_order_iff_injection.
Print Assumptions hcs_injection_compose.
Print Assumptions hcs_order_transitive.
Print Assumptions hcs_order_proper.
Print Assumptions hcs_order_zero.
Print Assumptions hcs_order_adjoin.
Print Assumptions hcs_order_successor.
