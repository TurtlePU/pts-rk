(** Internal set constructors for cardinal representatives. All witnesses are
    objects of the actual rank core; comprehension uses displayed H formulas.
    The carrier is not assumed finite in the surrounding Rocq metatheory. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore HSetoidFiniteRank.
From Hw Require Export HSetoidRewrite.
Unset Implicit Arguments.

Record h_ordinal_trichotomy_laws : Prop := {
  hot_trichotomy : forall M, hs_model M -> forall a b,
    hss_ordinal M a -> hss_ordinal M b ->
    hs_membership M a b \/ hs_equality M a b \/ hs_membership M b a
}.

Theorem hss_ordinal_trichotomy M (classic : h_classical)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b,
  hss_ordinal M a -> hss_ordinal M b ->
  hs_membership M a b \/ hs_equality M a b \/ hs_membership M b a.
Proof. exact (hot_trichotomy trichotomy_laws M). Qed.

Theorem hss_rank_core_common_ambient M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall x y,
  hss_rank_core M x -> hss_rank_core M y ->
  exists c, hss_rank_core M c /\ hs_membership M x c /\ hs_membership M y c.
Proof.
  intros HM x y [a [Ha Hxa]] [b [Hb Hyb]].
  destruct (hss_ordinal_trichotomy M classic trichotomy_laws HM a b
    (proj1 (proj1 Ha)) (proj1 (proj1 Hb))) as [Hab|[Eab|Hba]].
  - exists (hs_hierarchy M b). split.
    + apply (hss_rank_core_vclosed M rank_laws HM), (hss_core_nat_in_core M classic rank_laws HM), Hb.
    + split; [exact (hss_member_v_subset M rank_laws HM a b Hab x Hxa)|exact Hyb].
  - exists (hs_hierarchy M b). split.
    + apply (hss_rank_core_vclosed M rank_laws HM), (hss_core_nat_in_core M classic rank_laws HM), Hb.
    + split; [|exact Hyb].
      hs_setoid M classic HM. now setoid_rewrite <- Eab.
  - exists (hs_hierarchy M a). split.
    + apply (hss_rank_core_vclosed M rank_laws HM), (hss_core_nat_in_core M classic rank_laws HM), Ha.
    + split; [exact Hxa|exact (hss_member_v_subset M rank_laws HM b a Hba y Hyb)].
Qed.

Theorem hss_rank_core_comprehension M (classic : h_classical) : hs_model M ->
  forall a rho p, hss_rank_core M a -> formula_wf TH p = true ->
  exists y, hss_rank_core M y /\ forall z, hs_membership M z y <->
    hs_membership M z a /\ hs_formula_denote M (hs_extend M z rho) p.
Proof.
  intros HM a rho p Ha Hp. destruct (hs_model_separation M classic HM a rho p Hp) as [y Hy].
  exists y. split; [|exact Hy]. eapply hss_rank_core_subset_closed; [exact classic|exact HM|exact Ha|].
  intros z Hz. apply Hy in Hz. tauto.
Qed.

Definition hcs_pair M a b p := forall z,
  hs_membership M z p <-> hs_equality M z a \/ hs_equality M z b.
Definition hcs_opair M a b p := exists s t,
  (hcs_pair M a a s /\ hcs_pair M a b t) /\ hcs_pair M s t p.

Theorem hcs_pair_morphism M (classic : h_classical) (HM : hs_model M) :
  Proper (hs_equality M ==> hs_equality M ==> hs_equality M ==> iff) (hcs_pair M).
Proof.
  intros a a' Ea b b' Eb p p' Ep. hs_setoid M classic HM. unfold hcs_pair.
  setoid_rewrite Ea. setoid_rewrite Eb. now setoid_rewrite Ep.
Qed.
Theorem hcs_opair_morphism M (classic : h_classical) (HM : hs_model M) :
  Proper (hs_equality M ==> hs_equality M ==> hs_equality M ==> iff) (hcs_opair M).
Proof.
  intros a a' Ea b b' Eb p p' Ep. hs_setoid M classic HM.
  pose proof (hcs_pair_morphism M classic HM). unfold hcs_opair.
  setoid_rewrite Ea. setoid_rewrite Eb. now setoid_rewrite Ep.
Qed.

Ltac hcs_setoid M classic HM :=
  hs_setoid M classic HM;
  let P := fresh "Hhcs_pair" in pose proof (hcs_pair_morphism M classic HM) as P;
  let O := fresh "Hhcs_opair" in pose proof (hcs_opair_morphism M classic HM) as O.
Theorem hcs_pair_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_pair_template <-> hcs_pair M (rho 0) (rho 1) (rho 2).
Proof.
  unfold h_pair_template, hcs_pair. rewrite hss_denote_all.
  setoid_rewrite (hss_denote_iff M classic). setoid_rewrite (hss_denote_or M classic).
  setoid_rewrite hss_denote_mem. setoid_rewrite hss_denote_eq.
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_pair_formula_denote M (classic : h_classical) rho a b p :
  hs_formula_denote M rho (h_pair_formula a b p) <->
  hcs_pair M (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho p).
Proof.
  unfold h_pair_formula. rewrite hss_instance_denote, (hcs_pair_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hcs_opair_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_opair_template <-> hcs_opair M (rho 0) (rho 1) (rho 2).
Proof.
  unfold h_opair_template, hcs_opair.
  repeat setoid_rewrite (hss_denote_ex M classic).
  repeat setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hcs_pair_formula_denote M classic).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_opair_formula_denote M (classic : h_classical) rho a b p :
  hs_formula_denote M rho (h_opair_formula a b p) <->
  hcs_opair M (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho p).
Proof.
  unfold h_opair_formula. rewrite hss_instance_denote, (hcs_opair_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hcs_pair_left M : hs_model M -> forall a b p,
  hcs_pair M a b p -> hs_membership M a p.
Proof. intros HM a b p H. apply H. left. now apply hs_model_reflexive. Qed.
Theorem hcs_pair_right M : hs_model M -> forall a b p,
  hcs_pair M a b p -> hs_membership M b p.
Proof. intros HM a b p H. apply H. right. now apply hs_model_reflexive. Qed.

Theorem hcs_pair_bound M (classic : h_classical) : hs_model M -> forall a b p c,
  hcs_pair M a b p -> hs_membership M a c -> hs_membership M b c -> hss_subset M p c.
Proof.
  intros HM a b p c Hp Ha Hb z Hz. hs_setoid M classic HM.
  apply Hp in Hz as [E|E]; now setoid_rewrite E.
Qed.

Theorem hcs_pair_core_exists M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b,
  hss_rank_core M a -> hss_rank_core M b -> exists p, hss_rank_core M p /\ hcs_pair M a b p.
Proof.
  intros HM a b Ha Hb.
  destruct (hss_rank_core_common_ambient M classic rank_laws trichotomy_laws HM a b Ha Hb)
    as [c [Hc [Hac Hbc]]].
  destruct (hss_rank_core_comprehension M classic HM c
    (fun n => match n with 0 => a | _ => b end)
    (Or (Eq (Var 0) (Var 1)) (Eq (Var 0) (Var 2))) Hc eq_refl) as [p [Hp Hspec]].
  exists p. split; [exact Hp|]. intro z. rewrite Hspec, (hss_denote_or M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend]. split; [tauto|].
  intro H. split; [|exact H]. hs_setoid M classic HM.
  destruct H as [E|E]; now setoid_rewrite E.
Qed.

Theorem hcs_opair_core_exists M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b,
  hss_rank_core M a -> hss_rank_core M b -> exists p, hss_rank_core M p /\ hcs_opair M a b p.
Proof.
  intros HM a b Ha Hb.
  destruct (hcs_pair_core_exists M classic rank_laws trichotomy_laws HM a a Ha Ha) as [s [Hs Hss]].
  destruct (hcs_pair_core_exists M classic rank_laws trichotomy_laws HM a b Ha Hb) as [t [Ht Hst]].
  destruct (hcs_pair_core_exists M classic rank_laws trichotomy_laws HM s t Hs Ht) as [p [Hp Hsp]].
  exists p. split; [exact Hp|]. exists s,t. auto.
Qed.

Theorem hcs_opair_bound M (classic : h_classical) : hs_model M -> forall a b t d p q,
  hs_membership M a d -> hs_membership M b d -> hss_pow M d p -> hss_pow M p q ->
  hcs_opair M a b t -> hs_membership M t q.
Proof.
  intros HM a b t d p q Ha Hb Hp Hq [s [u [[Hs Hu] Ht]]].
  apply (proj2 (Hq t)). eapply hcs_pair_bound; [exact classic|exact HM|exact Ht| |].
  - apply (proj2 (Hp s)). eapply hcs_pair_bound; eauto.
  - apply (proj2 (Hp u)). eapply hcs_pair_bound; eauto.
Qed.

Definition hcs_product_member_template : formula :=
  Ex (And (mem (Var 0) (Var 2))
    (Ex (And (mem (Var 0) (Var 4)) (h_opair_formula (Var 1) (Var 0) (Var 2))))).
Definition hcs_product M a b p := forall z, hs_membership M z p <->
  exists x, hs_membership M x a /\ exists y, hs_membership M y b /\ hcs_opair M x y z.

Theorem hcs_product_member_language : formula_wf TH hcs_product_member_template = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hcs_product_member_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_product_member_template <->
  exists x, hs_membership M x (rho 1) /\ exists y,
    hs_membership M y (rho 2) /\ hcs_opair M x y (rho 0).
Proof.
  unfold hcs_product_member_template.
  repeat first [progress setoid_rewrite (hcs_opair_formula_denote M classic)
    |progress setoid_rewrite (hss_denote_ex M classic)
    |progress setoid_rewrite (hss_denote_and M classic)].
  setoid_rewrite hss_denote_mem.
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_product_core_exists M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b,
  hss_rank_core M a -> hss_rank_core M b -> exists p, hss_rank_core M p /\ hcs_product M a b p.
Proof.
  intros HM a b Ha Hb.
  destruct (hss_rank_core_common_ambient M classic rank_laws trichotomy_laws HM a b Ha Hb)
    as [c [Hc [Hac Hbc]]].
  pose proof (hss_rank_core_vclosed M rank_laws HM c Hc) as Hd.
  destruct (hss_rank_core_pow_total M classic rank_laws HM (hs_hierarchy M c) Hd) as [p [Hp Hpcore]].
  destruct (hss_rank_core_pow_total M classic rank_laws HM p Hpcore) as [q [Hq Hqcore]].
  destruct (hss_rank_core_comprehension M classic HM q
    (fun n => match n with 0 => a | _ => b end) hcs_product_member_template Hqcore
    hcs_product_member_language) as [r [Hr Hspec]].
  exists r. split; [exact Hr|]. intro z. rewrite Hspec, (hcs_product_member_denote M classic).
  cbn [hs_extend]. split; [tauto|]. intro Hz. split; [|exact Hz].
  destruct Hz as [x [Hx [y [Hy Hxy]]]].
  eapply hcs_opair_bound; [exact classic|exact HM| | |exact Hp|exact Hq|exact Hxy].
  - exact (hss_v_transitive M rank_laws HM c a (hss_member_in_v M rank_laws HM a c Hac) x Hx).
  - exact (hss_v_transitive M rank_laws HM c b (hss_member_in_v M rank_laws HM b c Hbc) y Hy).
Qed.

Print Assumptions hss_rank_core_comprehension.
Print Assumptions hcs_pair_core_exists.
Print Assumptions hcs_opair_core_exists.
Print Assumptions hcs_product_core_exists.

Theorem hcs_pair_unique M (classic : h_classical) : hs_model M -> forall a b p q,
  hcs_pair M a b p -> hcs_pair M a b q -> hs_equality M p q.
Proof.
  intros HM a b p q Hp Hq. apply (proj2 (hs_model_extensionality M classic HM p q)).
  intro z. specialize (Hp z). specialize (Hq z). tauto.
Qed.

Theorem hcs_pair_transport M (classic : h_classical) : hs_model M -> forall a a' b b' p p',
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M p p' ->
  hcs_pair M a b p -> hcs_pair M a' b' p'.
Proof.
  intros HM a a' b b' p p' Ea Eb Ep H. hcs_setoid M classic HM.
  setoid_rewrite <- Ea. setoid_rewrite <- Eb. now setoid_rewrite <- Ep.
Qed.

Theorem hcs_pair_right_injective M : hs_model M -> forall a b c p,
  hcs_pair M a b p -> hcs_pair M a c p -> hs_equality M b c.
Proof.
  intros HM a b c p Hb Hc.
  pose proof (proj1 (Hc b) (hcs_pair_right M HM a b p Hb)) as Hbc.
  destruct Hbc as [Hba|Hbc]; [|exact Hbc].
  pose proof (proj1 (Hb c) (hcs_pair_right M HM a c p Hc)) as Hcb.
  destruct Hcb as [Hca|Hcb]; [|now apply hs_model_symmetric].
  eapply hs_model_transitive; [exact HM|exact Hba|now apply hs_model_symmetric].
Qed.

Theorem hcs_opair_injective M (classic : h_classical) : hs_model M -> forall a b c d p,
  hcs_opair M a b p -> hcs_opair M c d p -> hs_equality M a c /\ hs_equality M b d.
Proof.
  intros HM a b c d p [s [t [[Hs Ht] Hst]]] [u [v [[Hu Hv] Huv]]].
  hcs_setoid M classic HM.
  assert (Eac : hs_equality M a c).
  { pose proof (proj1 (Huv s) (hcs_pair_left M HM s t p Hst)) as Hsu.
    destruct Hsu as [Esu|Esv].
    - assert (Hau : hs_membership M a u).
      { setoid_rewrite <- Esu. exact (hcs_pair_left M HM a a s Hs). }
      apply Hu in Hau. tauto.
    - assert (Hcs : hs_membership M c s).
      { setoid_rewrite Esv. exact (hcs_pair_left M HM c d v Hv). }
      apply Hs in Hcs. destruct Hcs; now symmetry. }
  split; [exact Eac|].
  assert (Esu : hs_equality M s u).
  { apply (hcs_pair_unique M classic HM c c s u); [|exact Hu].
    now setoid_rewrite <- Eac. }
  assert (Hsv : hcs_pair M s v p) by (now setoid_rewrite Esu).
  pose proof (hcs_pair_right_injective M HM s t v p Hst Hsv) as Etv.
  apply (hcs_pair_right_injective M HM a b d t Ht).
  setoid_rewrite Eac. now setoid_rewrite Etv.
Qed.

Theorem hcs_opair_transport M (classic : h_classical) : hs_model M -> forall a a' b b' p p',
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M p p' ->
  hcs_opair M a b p -> hcs_opair M a' b' p'.
Proof.
  intros HM a a' b b' p p' Ea Eb Ep H. hcs_setoid M classic HM.
  setoid_rewrite <- Ea. setoid_rewrite <- Eb. now setoid_rewrite <- Ep.
Qed.

Definition hcs_edge M f a b := exists t, hs_membership M t f /\ hcs_opair M a b t.

Record hcs_function M f a b : Prop := {
  hcf_typed : forall t, hs_membership M t f ->
    exists x y, hs_membership M x a /\ hs_membership M y b /\ hcs_opair M x y t;
  hcf_total : forall x, hs_membership M x a ->
    exists y, hs_membership M y b /\ hcs_edge M f x y;
  hcf_functional : forall x y z, hcs_edge M f x y -> hcs_edge M f x z -> hs_equality M y z
}.
Record hcs_bijection M f a b : Prop := {
  hcb_function : hcs_function M f a b;
  hcb_injective : forall x y z, hcs_edge M f x z -> hcs_edge M f y z -> hs_equality M x y;
  hcb_surjective : forall y, hs_membership M y b ->
    exists x, hs_membership M x a /\ hcs_edge M f x y
}.
Definition hcs_equinumerous M a b := exists f, hcs_bijection M f a b.

Definition hcs_identity_member_template :=
  Ex (And (mem (Var 0) (Var 2)) (h_opair_formula (Var 0) (Var 0) (Var 1))).
Definition hcs_identity M a f := forall t, hs_membership M t f <->
  exists x, hs_membership M x a /\ hcs_opair M x x t.

Theorem hcs_identity_member_language : formula_wf TH hcs_identity_member_template = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hcs_identity_member_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_identity_member_template <->
  exists x, hs_membership M x (rho 1) /\ hcs_opair M x x (rho 0).
Proof.
  unfold hcs_identity_member_template.
  repeat first [progress setoid_rewrite (hcs_opair_formula_denote M classic)
    |progress setoid_rewrite (hss_denote_ex M classic)
    |progress setoid_rewrite (hss_denote_and M classic)].
  setoid_rewrite hss_denote_mem. cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_identity_core_exists M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a,
  hss_rank_core M a -> exists f, hss_rank_core M f /\ hcs_identity M a f.
Proof.
  intros HM a Ha. destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM a a Ha Ha)
    as [p [Hp Hproduct]].
  destruct (hss_rank_core_comprehension M classic HM p (fun _ => a)
    hcs_identity_member_template Hp hcs_identity_member_language) as [f [Hf Hspec]].
  exists f. split; [exact Hf|]. intro t. rewrite Hspec, (hcs_identity_member_denote M classic).
  cbn [hs_extend]. split; [tauto|]. intros H. split; [|exact H].
  destruct H as [x [Hx Hxx]]. apply (proj2 (Hproduct t)). exists x. split; [exact Hx|].
  exists x. auto.
Qed.

Theorem hcs_identity_edge M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a f x y,
  hss_rank_core M a -> hcs_identity M a f ->
  (hcs_edge M f x y <-> hs_membership M x a /\ hs_equality M x y).
Proof.
  intros HM a f x y Ha Hidentity. hcs_setoid M classic HM. split.
  - intros [t [Ht Hxy]]. apply Hidentity in Ht as [z [Hz Hzz]].
    destruct (hcs_opair_injective M classic HM x y z z t Hxy Hzz) as [Exz Eyz]. split.
    + now setoid_rewrite Exz.
    + transitivity z; [exact Exz|now symmetry].
  - intros [Hx Exy].
    pose proof (hss_rank_core_transitive M rank_laws HM x a Ha Hx) as Hxcore.
    destruct (hcs_opair_core_exists M classic rank_laws trichotomy_laws HM x x Hxcore Hxcore)
      as [t [Htcore Hxx]]. exists t. split.
    + apply (proj2 (Hidentity t)). exists x. auto.
    + now setoid_rewrite <- Exy.
Qed.

Theorem hcs_equinumerous_reflexive M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a,
  hss_rank_core M a -> hcs_equinumerous M a a.
Proof.
  intros HM a Ha. destruct (hcs_identity_core_exists M classic rank_laws trichotomy_laws HM a Ha)
    as [f [Hf Hid]]. exists f. constructor.
  - constructor.
    + intros t Ht. apply Hid in Ht as [x [Hx Hxx]]. exists x,x. auto.
    + intros x Hx. exists x. split; [exact Hx|].
      apply (proj2 (hcs_identity_edge M classic rank_laws trichotomy_laws HM a f x x Ha Hid)).
      split; [exact Hx|now apply hs_model_reflexive].
    + intros x y z Hy Hz. apply (hcs_identity_edge M classic rank_laws trichotomy_laws HM a f x y Ha Hid) in Hy.
      apply (hcs_identity_edge M classic rank_laws trichotomy_laws HM a f x z Ha Hid) in Hz.
      eapply hs_model_euclidean; [exact HM|exact (proj2 Hy)|exact (proj2 Hz)].
  - intros x y z Hx Hy. apply (hcs_identity_edge M classic rank_laws trichotomy_laws HM a f x z Ha Hid) in Hx.
    apply (hcs_identity_edge M classic rank_laws trichotomy_laws HM a f y z Ha Hid) in Hy.
    eapply hs_model_transitive; [exact HM|exact (proj2 Hx)|now apply hs_model_symmetric].
  - intros y Hy. exists y. split; [exact Hy|].
    apply (proj2 (hcs_identity_edge M classic rank_laws trichotomy_laws HM a f y y Ha Hid)).
    split; [exact Hy|now apply hs_model_reflexive].
Qed.

Print Assumptions hcs_opair_injective.
Print Assumptions hcs_product_member_denote.
Print Assumptions hcs_identity_core_exists.
Print Assumptions hcs_equinumerous_reflexive.

Print Assumptions hcs_pair_morphism.
Print Assumptions hcs_opair_morphism.
