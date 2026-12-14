(** Order, domain and interval laws for the exact full-NAT addition graph. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation HOrdinalGraphs
  HSetSemantics HSetoidSemantics HSetoidFacts HSetoidScopedSemantics HSetoidRankCore
  HSetoidCardinalSets HNativeLaws HStandardNumerals HFullNatInduction
  HFullNatGraphs HFullNatGraphLaws HFullNatAdditionAlgebra.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Local Opaque hfg_add h_full_nat_add_formula h_full_nat_add_template hfg_nat_formula hs_formula_denote.

Theorem hfd_le_proper M (classic : h_classical) (HM : hs_model M) a a' b b' :
  hs_equality M a a' -> hs_equality M b b' -> (hfa_le M a b <-> hfa_le M a' b').
Proof.
  intros Ea Eb. unfold hfa_le.
  rewrite (hs_model_membership_congruent M classic HM a a' b b' Ea Eb),
    (hs_model_equality_congruent M HM a a' b b' Ea Eb). reflexivity.
Qed.
Theorem hfd_le_refl M (HM : hs_model M) a : hfa_le M a a.
Proof. right. apply hs_model_reflexive, HM. Qed.
Theorem hfd_nat_below M (classic : h_classical) (HM : hs_model M) a b :
  hss_nat M b -> hfa_le M a b -> hss_nat M a.
Proof.
  intros Hb [Hab|Eab]; [exact (hss_nat_member M classic HM b a Hb Hab)|].
  exact (hss_nat_proper M classic HM b a (hs_model_symmetric M HM a b Eab) Hb).
Qed.
Theorem hfd_le_member M (classic : h_classical) (HM : hs_model M) a b c :
  hss_nat M c -> hfa_le M a b -> hs_membership M b c -> hs_membership M a c.
Proof.
  intros Hc [Hab|Eab] Hbc.
  - exact (proj1 (proj1 Hc) b Hbc a Hab).
  - exact (proj2 (hs_model_membership_congruent M classic HM a b c c Eab
      (hs_model_reflexive M HM c)) Hbc).
Qed.
Theorem hfd_le_trans M (classic : h_classical) (HM : hs_model M) a b c :
  hss_nat M c -> hfa_le M a b -> hfa_le M b c -> hfa_le M a c.
Proof.
  intros Hc Hab [Hbc|Ebc].
  - left. exact (hfd_le_member M classic HM a b c Hc Hab Hbc).
  - exact (proj1 (hfd_le_proper M classic HM a a b c (hs_model_reflexive M HM a) Ebc) Hab).
Qed.
Theorem hfd_le_antisymmetric M (classic : h_classical) (HM : hs_model M) a b :
  hss_nat M a -> hfa_le M a b -> hfa_le M b a -> hs_equality M a b.
Proof.
  intros Ha [Hab|Eab] [Hba|Eba]; try exact Eab.
  - exfalso. exact (hsn_no_self M classic HM a (proj1 (proj1 Ha) b Hba a Hab)).
  - exact (hs_model_symmetric M HM b a Eba).
Qed.
Theorem hfd_nat_subset_le M (classic : h_classical) (HM : hs_model M) a b :
  hss_nat M a -> hss_nat M b -> hss_subset M a b -> hfa_le M a b.
Proof.
  intros Ha Hb Hsub.
  destruct (hss_ordinal_trichotomy M classic (hn_ordinal_trichotomy_laws classic) HM a b
    (proj1 Ha) (proj1 Hb)) as [Hab|[Eab|Hba]]; [now left|now right|].
  exfalso. exact (hsn_no_self M classic HM b (Hsub b Hba)).
Qed.
Theorem hfd_zero_le M (classic : h_classical) (HM : hs_model M) z a :
  hss_empty M z -> hss_nat M a -> hfa_le M z a.
Proof.
  intros Hz Ha.
  destruct (hss_ordinal_trichotomy M classic (hn_ordinal_trichotomy_laws classic) HM z a
    (proj1 (hsn_empty_natural M classic HM z Hz)) (proj1 Ha)) as [Hza|[Eza|Haz]];
    [now left|now right|exfalso; exact (Hz a Haz)].
Qed.
Theorem hfd_le_zero M (classic : h_classical) (HM : hs_model M) a z :
  hss_empty M z -> hfa_le M a z -> hss_empty M a.
Proof.
  intros Hz [Haz|Eaz]; [exfalso; exact (Hz a Haz)|].
  exact (hsn_numeral_proper M classic HM 0 z a (hs_model_symmetric M HM a z Eaz) Hz).
Qed.
Theorem hfd_successor_order M (classic : h_classical) (HM : hs_model M) a b c :
  hss_successor M b c -> (hfa_le M a c <-> hfa_le M a b \/ hs_equality M a c).
Proof.
  intro Hbc. unfold hfa_le. rewrite (Hbc a). tauto.
Qed.
Theorem hfd_successor_below M (classic : h_classical) (HM : hs_model M) a b :
  hss_nat M a -> hss_nat M b -> hs_membership M a b ->
  exists s, hss_successor M a s /\ hfa_le M s b.
Proof.
  intros Ha Hb Hab.
  destruct (hss_successor_exists M classic (hn_rank_core_laws classic) HM a b Hab) as [s Has].
  exists s. split; [exact Has|].
  apply (hfd_nat_subset_le M classic HM s b (hss_nat_successor M classic HM a s Ha Has) Hb).
  intros z Hz. apply Has in Hz as [Eza|Hza].
  - exact (proj2 (hs_model_membership_congruent M classic HM z a b b Eza
      (hs_model_reflexive M HM b)) Hab).
  - exact (proj1 (proj1 Hb) a Hab z Hza).
Qed.

Definition hfd_predecessors_template :=
  All (All (Imp (h_full_nat_add_formula (Var 3) (Var 2) (Var 1))
    (Imp (mem (Var 0) (Var 2))
      (Ex (And (mem (Var 0) (Var 2)) (h_full_nat_add_formula (Var 4) (Var 1) (Var 0))))))).

Theorem hfd_predecessors_definable M (classic : h_classical) a :
  hfn_definable M (fun b => forall c j, hfg_add M a b c -> hs_membership M j b ->
    exists v, hs_membership M v c /\ hfg_add M a j v).
Proof.
  exists hfd_predecessors_template, (fun _ => a). split.
  - unfold hfd_predecessors_template. cbn [formula_wf Ex And mem].
    repeat rewrite hfa_add_formula_language by reflexivity. reflexivity.
  - intro b. unfold hfd_predecessors_template. hfa_denote M classic. reflexivity.
Qed.

Theorem hfd_add_predecessors M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c j :
  hfg_add M a b c -> hs_membership M j b ->
  exists v, hs_membership M v c /\ hfg_add M a j v.
Proof.
  assert (Hall : forall b, hss_nat M b -> forall c j, hfg_add M a b c -> hs_membership M j b ->
    exists v, hs_membership M v c /\ hfg_add M a j v).
  { apply (hfn_definable_induction M classic HM _ (hfd_predecessors_definable M classic a)).
    - intros z Hz Hz0 c0 j0 Hsum Hj. exfalso. exact (Hz0 j0 Hj).
    - intros n s Hn Hs Hns IH c0 j0 Hsum Hj.
      destruct (proj1 (hfg_add_successor M classic cert HM a n s c0 Hns) Hsum) as [r [Hr Hrc]].
      apply Hns in Hj as [Ejn|Hjn].
      + exists r. split; [exact (hss_successor_member M HM r c0 Hrc)|].
        apply (proj1 (hfa_add_proper M classic HM a a n j0 r r
          (hs_model_reflexive M HM a) (hs_model_symmetric M HM j0 n Ejn)
          (hs_model_reflexive M HM r))). exact Hr.
      + destruct (IH r j0 Hr Hjn) as [v [Hvr Hav]]. exists v. split; [|exact Hav].
        apply Hrc. right. exact Hvr. }
  intros Hsum Hj. exact (Hall b (proj1 (proj2 (hfg_add_naturals M classic HM a b c Hsum))) c j Hsum Hj).
Qed.

Theorem hfd_add_right_decreasing M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c j :
  hfg_add M a b c -> hfa_le M j b -> exists v, hfa_le M v c /\ hfg_add M a j v.
Proof.
  intros Hsum [Hjb|Ejb].
  - destruct (hfd_add_predecessors M classic HM cert a b c j Hsum Hjb) as [v [Hvc Hav]].
    exists v. split; [now left|exact Hav].
  - exists c. split; [apply hfd_le_refl, HM|].
    apply (proj1 (hfa_add_proper M classic HM a a b j c c (hs_model_reflexive M HM a)
      (hs_model_symmetric M HM j b Ejb) (hs_model_reflexive M HM c))). exact Hsum.
Qed.

Theorem hfd_add_left_decreasing M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c j :
  hfg_add M a b c -> hfa_le M j a -> exists v, hfa_le M v c /\ hfg_add M j b v.
Proof.
  intros Hsum Hja.
  destruct (hfd_add_right_decreasing M classic HM cert b a c j
    (hfa_add_commute M classic HM cert a b c Hsum) Hja) as [v [Hvc Hbv]].
  exists v. split; [exact Hvc|exact (hfa_add_commute M classic HM cert b j v Hbv)].
Qed.

Theorem hfd_add_bounds M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c :
  hfg_add M a b c -> hfa_le M a c /\ hfa_le M b c.
Proof.
  intro Hsum. destruct (hfg_add_naturals M classic HM a b c Hsum) as [Ha [Hb Hc]].
  destruct (hfg_add_bounds M classic cert HM a b c Hsum) as [Hac Hbc].
  split; apply (hfd_nat_subset_le M classic HM); assumption.
Qed.

Theorem hfd_add_right_strict M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c e v :
  hfg_add M a b c -> hfg_add M a e v -> hs_membership M b e -> hs_membership M c v.
Proof.
  intros Habc Haev Hbe.
  destruct (hfd_add_predecessors M classic HM cert a e v b Haev Hbe) as [r [Hrv Habr]].
  exact (proj2 (hs_model_membership_congruent M classic HM c r v v
    (hfa_add_functional M classic HM cert a b c r Habc Habr) (hs_model_reflexive M HM v)) Hrv).
Qed.

Theorem hfd_add_right_order M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c e v :
  hfg_add M a b c -> hfg_add M a e v -> (hfa_le M b e <-> hfa_le M c v).
Proof.
  intros Habc Haev. split.
  - intros [Hbe|Ebe].
    + left. exact (hfd_add_right_strict M classic HM cert a b c e v Habc Haev Hbe).
    + right. apply (hfa_add_functional M classic HM cert a e c v); [|exact Haev].
      exact (proj1 (hfa_add_proper M classic HM a a b e c c
        (hs_model_reflexive M HM a) Ebe (hs_model_reflexive M HM c)) Habc).
  - intro Hcv.
    destruct (hfg_add_naturals M classic HM a b c Habc) as [Ha [Hb Hc]].
    pose proof (proj1 (proj2 (hfg_add_naturals M classic HM a e v Haev))) as He.
    destruct (hss_ordinal_trichotomy M classic (hn_ordinal_trichotomy_laws classic) HM b e
      (proj1 Hb) (proj1 He)) as [Hbe|[Ebe|Heb]]; [now left|now right|].
    pose proof (hfd_add_right_strict M classic HM cert a e v b c Haev Habc Heb) as Hvc.
    exfalso. apply (hsn_no_self M classic HM c).
    exact (hfd_le_member M classic HM c v c Hc Hcv Hvc).
Qed.

Theorem hfd_add_right_cancel M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c e :
  hfg_add M a b c -> hfg_add M a e c -> hs_equality M b e.
Proof.
  intros Habc Haec.
  apply (hfd_le_antisymmetric M classic HM b e
    (proj1 (proj2 (hfg_add_naturals M classic HM a b c Habc)))).
  - apply (proj2 (hfd_add_right_order M classic HM cert a b c e c Habc Haec)), hfd_le_refl, HM.
  - apply (proj2 (hfd_add_right_order M classic HM cert a e c b c Haec Habc)), hfd_le_refl, HM.
Qed.

Definition hfd_interval_template :=
  All (Imp (hfg_nat_formula (Var 0)) (Imp (hfa_le_formula (Var 0) (Var 1))
    (Ex (h_full_nat_add_formula (Var 1) (Var 0) (Var 2))))).

Theorem hfd_interval_definable M (classic : h_classical) :
  hfn_definable M (fun c => forall a, hss_nat M a -> hfa_le M a c -> exists b, hfg_add M a b c).
Proof.
  exists hfd_interval_template, (fun _ => hs_default M). split.
  - unfold hfd_interval_template, hfa_le_formula. cbn [formula_wf Ex Or mem].
    rewrite hfa_nat_formula_language by reflexivity.
    rewrite hfa_add_formula_language by reflexivity. reflexivity.
  - intro c. unfold hfd_interval_template. hfa_denote M classic. reflexivity.
Qed.

Theorem hfd_add_interval M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a c :
  hss_nat M a -> hss_nat M c -> hfa_le M a c -> exists b, hfg_add M a b c.
Proof.
  assert (Hall : forall c, hss_nat M c -> forall a, hss_nat M a -> hfa_le M a c ->
    exists b, hfg_add M a b c).
  { apply (hfn_definable_induction M classic HM _ (hfd_interval_definable M classic)).
    - intros z Hz Hz0 a0 Ha Haz. exists z.
      apply (proj2 (hfg_add_zero M classic cert HM a0 z z Ha Hz0)).
      exact (hsn_numeral_unique M classic HM 0 z a0 Hz0 (hfd_le_zero M classic HM a0 z Hz0 Haz)).
    - intros n s Hn Hs Hns IH a0 Ha Has.
      apply (proj1 (hfd_successor_order M classic HM a0 n s Hns)) in Has.
      destruct Has as [Han|Eas].
      + destruct (IH a0 Ha Han) as [b Habn].
        pose proof (proj2 (hfd_add_bounds M classic HM cert a0 b n Habn)) as Hbn.
        assert (Hbs : hs_membership M b s).
        { exact (hfd_le_member M classic HM b n s Hs Hbn (hss_successor_member M HM n s Hns)). }
        destruct (hss_successor_exists M classic (hn_rank_core_laws classic) HM b s Hbs) as [d Hbd].
        exists d. apply (proj2 (hfg_add_successor M classic cert HM a0 b d s Hbd)).
        exists n. auto.
      + destruct (hsn_empty_exists M classic HM) as [z Hz]. exists z.
        apply (proj2 (hfg_add_zero M classic cert HM a0 z s Ha Hz)).
        exact (hs_model_symmetric M HM a0 s Eas). }
  intros Ha Hc Hac. exact (Hall c Hc a Ha Hac).
Qed.

Definition hfd_associative_template :=
  All (All (Imp (h_full_nat_add_formula (Var 4) (Var 2) (Var 1))
    (Iff (h_full_nat_add_formula (Var 5) (Var 2) (Var 0))
      (h_full_nat_add_formula (Var 3) (Var 1) (Var 0))))).

Theorem hfd_associative_definable M (classic : h_classical) a b x :
  hfn_definable M (fun c => forall y z, hfg_add M b c y ->
    (hfg_add M x c z <-> hfg_add M a y z)).
Proof.
  exists hfd_associative_template, (fun i => match i with 0 => a | 1 => b | _ => x end). split.
  - unfold hfd_associative_template. cbn [formula_wf Iff And].
    repeat rewrite hfa_add_formula_language by reflexivity. reflexivity.
  - intro c. unfold hfd_associative_template. hfa_denote M classic. reflexivity.
Qed.

Theorem hfd_add_associative M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b x c y z :
  hfg_add M a b x -> hfg_add M b c y ->
  (hfg_add M x c z <-> hfg_add M a y z).
Proof.
  intro Habx. destruct (hfg_add_naturals M classic HM a b x Habx) as [Ha [Hb Hx]].
  assert (Hall : forall c, hss_nat M c -> forall y z, hfg_add M b c y ->
    (hfg_add M x c z <-> hfg_add M a y z)).
  { apply (hfn_definable_induction M classic HM _ (hfd_associative_definable M classic a b x)).
    - intros e He He0 y0 z0 Hby.
      pose proof (proj1 (hfg_add_zero M classic cert HM b e y0 Hb He0) Hby) as Eyb.
      split.
      + intro Hxz. pose proof (proj1 (hfg_add_zero M classic cert HM x e z0 Hx He0) Hxz) as Ezx.
        exact (proj1 (hfa_add_proper M classic HM a a b y0 x z0
          (hs_model_reflexive M HM a) (hs_model_symmetric M HM y0 b Eyb)
          (hs_model_symmetric M HM z0 x Ezx)) Habx).
      + intro Hayz. apply (proj2 (hfg_add_zero M classic cert HM x e z0 Hx He0)).
        apply (hfa_add_functional M classic HM cert a b z0 x); [|exact Habx].
        exact (proj1 (hfa_add_proper M classic HM a a y0 b z0 z0
          (hs_model_reflexive M HM a) Eyb (hs_model_reflexive M HM z0)) Hayz).
    - intros n s Hn Hs Hns IH y0 z0 Hby.
      destruct (proj1 (hfg_add_successor M classic cert HM b n s y0 Hns) Hby) as [q [Hbq Hqy]].
      split.
      + intro Hxz.
        destruct (proj1 (hfg_add_successor M classic cert HM x n s z0 Hns) Hxz) as [r [Hxr Hrz]].
        apply (proj2 (hfg_add_successor M classic cert HM a q y0 z0 Hqy)).
        exists r. split; [exact (proj1 (IH q r Hbq) Hxr)|exact Hrz].
      + intro Hayz.
        destruct (proj1 (hfg_add_successor M classic cert HM a q y0 z0 Hqy) Hayz) as [r [Har Hrz]].
        apply (proj2 (hfg_add_successor M classic cert HM x n s z0 Hns)).
        exists r. split; [exact (proj2 (IH q r Hbq) Har)|exact Hrz]. }
  intro Hby. exact (Hall c (proj1 (proj2 (hfg_add_naturals M classic HM b c y Hby))) y z Hby).
Qed.

Theorem hfd_add_associative_exists M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c z :
  (exists x, hfg_add M a b x /\ hfg_add M x c z) <->
  (exists y, hfg_add M b c y /\ hfg_add M a y z).
Proof.
  split.
  - intros [x [Hab Hxz]].
    destruct (hfd_add_left_decreasing M classic HM cert x c z b Hxz
      (proj2 (hfd_add_bounds M classic HM cert a b x Hab))) as [y [_ Hby]].
    exists y. split; [exact Hby|].
    exact (proj1 (hfd_add_associative M classic HM cert a b x c y z Hab Hby) Hxz).
  - intros [y [Hby Hay]].
    destruct (hfd_add_right_decreasing M classic HM cert a y z b Hay
      (proj1 (hfd_add_bounds M classic HM cert b c y Hby))) as [x [_ Hab]].
    exists x. split; [exact Hab|].
    exact (proj2 (hfd_add_associative M classic HM cert a b x c y z Hab Hby) Hay).
Qed.

Definition hfd_halving_template :=
  Ex (Ex (And (h_full_nat_add_formula (Var 1) (Var 0) (Var 2))
    (Or (Eq (Var 1) (Var 0)) (successor (Var 1) (Var 0))))).

Theorem hfd_halving_definable M (classic : h_classical) :
  hfn_definable M (fun a => exists u v, hfg_add M u v a /\
    (hs_equality M u v \/ hss_successor M u v)).
Proof.
  exists hfd_halving_template, (fun _ => hs_default M). split.
  - unfold hfd_halving_template. cbn [formula_wf Ex And Or].
    rewrite hfa_add_formula_language by reflexivity. reflexivity.
  - intro a. unfold hfd_halving_template.
    repeat setoid_rewrite (hss_denote_ex M classic).
    setoid_rewrite (hss_denote_and M classic).
    setoid_rewrite (hss_denote_or M classic).
    hfa_denote M classic. reflexivity.
Qed.

Theorem hfd_add_halving M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a : hss_nat M a ->
  exists u v, hfg_add M u v a /\ (hs_equality M u v \/ hss_successor M u v).
Proof.
  apply (hfn_definable_induction M classic HM _ (hfd_halving_definable M classic)).
  - intros e He He0. exists e, e. split.
    + apply (proj2 (hfg_add_zero M classic cert HM e e e He He0)). apply hs_model_reflexive, HM.
    + left. apply hs_model_reflexive, HM.
  - intros n s Hn Hs Hns [u [v [Hsum [Euv|Huv]]]].
    + pose proof (proj2 (hfd_add_bounds M classic HM cert u v n Hsum)) as Hvn.
      pose proof (hfd_le_member M classic HM v n s Hs Hvn (hss_successor_member M HM n s Hns)) as Hvs.
      destruct (hss_successor_exists M classic (hn_rank_core_laws classic) HM v s Hvs) as [w Hvw].
      exists u, w. split.
      * apply (proj2 (hfg_add_successor M classic cert HM u v w s Hvw)). exists n. auto.
      * right. exact (hsn_successor_proper M classic HM v u w w
          (hs_model_symmetric M HM u v Euv) (hs_model_reflexive M HM w) Hvw).
    + exists v, v. split.
      * exact (hfa_add_left_successor M classic HM cert u v v n s Huv Hsum Hns).
      * left. apply hs_model_reflexive, HM.
Qed.

Print Assumptions hfd_add_right_decreasing.
Print Assumptions hfd_add_left_decreasing.
Print Assumptions hfd_add_bounds.
Print Assumptions hfd_add_right_order.
Print Assumptions hfd_add_right_cancel.
Print Assumptions hfd_add_interval.
Print Assumptions hfd_add_associative_exists.
Print Assumptions hfd_add_halving.
