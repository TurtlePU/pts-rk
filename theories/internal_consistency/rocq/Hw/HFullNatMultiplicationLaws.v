(** Partial multiplication on every actual natural ordinal.  All induction
    predicates below are witnessed by concrete first-order H formulas. *)
From Stdlib Require Import Bool.Bool Lists.List.
From Hw Require Import Syntax Theories HOrdinalGraphs HSetSemantics HSetoidSemantics
  HSetoidFacts HSetoidScopedSemantics HStandardNumerals HFullNatInduction
  HFullNatGraphs HFullNatGraphLaws HFullNatProper HFullNatFunctionality
  HFullNatAdditionAlgebra HFullNatAdditionDomain HFullNatExponentLaws
  HFullNatStructure EARelationalSemantics SumArithmeticLaws HSetoidDenoteTactics.
Import ListNotations.
Unset Implicit Arguments.
Local Opaque hs_formula_denote hfg_mul hfg_add hfg_nat_formula
  h_full_nat_mul_template h_full_nat_add_template
  h_full_nat_mul_formula h_full_nat_add_formula.

Ltac hfm_denote M classic :=
  hss_denote_with M classic ltac:(
    first [progress setoid_rewrite (hfg_mul_formula_denote M)
      |hfa_denote_atoms M classic]).

Definition hfm_left_zero_template :=
  h_full_nat_mul_formula (Var 1) (Var 0) (Var 1).

Theorem hfm_left_zero_definable M (classic : h_classical) z :
  hfn_definable M (fun b => hfg_mul M z b z).
Proof.
  exists hfm_left_zero_template, (fun _ => z). split.
  - apply hfm_mul_formula_language; reflexivity.
  - intro b. unfold hfm_left_zero_template. hfm_denote M classic. reflexivity.
Qed.

Theorem hfm_mul_left_zero_value M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) z b :
  hss_empty M z -> hss_nat M b -> hfg_mul M z b z.
Proof.
  intro Hz0. pose proof (hsn_empty_natural M classic HM z Hz0) as Hz.
  apply (hfn_definable_induction M classic HM _ (hfm_left_zero_definable M classic z)).
  - intros e He He0. exact (proj2 (hfg_mul_zero M classic mul_cert HM z e z Hz He0) Hz0).
  - intros n s Hn Hs Hns IH.
    apply (proj2 (hfg_mul_successor M classic mul_cert HM z n s z Hns)).
    exists z. split; [exact IH|].
    exact (proj2 (hfg_add_zero M classic add_cert HM z z z Hz Hz0) (hs_model_reflexive M HM z)).
Qed.

Theorem hfm_mul_left_zero M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) z b c :
  hss_empty M z -> hss_nat M b -> (hfg_mul M z b c <-> hss_empty M c).
Proof.
  intros Hz0 Hb. pose proof (hfm_mul_left_zero_value M classic HM add_cert mul_cert z b Hz0 Hb) as Hzb.
  split.
  - intro Hzc. pose proof (hfm_mul_functional M classic HM add_cert mul_cert z b c z Hzc Hzb) as Ecz.
    exact (hsn_numeral_proper M classic HM 0 z c (hs_model_symmetric M HM c z Ecz) Hz0).
  - intro Hc0. exact (proj1 (hfg_mul_proper M classic HM z z b b z c
      (hs_model_reflexive M HM z) (hs_model_reflexive M HM b)
      (hsn_numeral_unique M classic HM 0 z c Hz0 Hc0)) Hzb).
Qed.

(** Reassociation creates only intermediate sums bounded by the given output. *)
Theorem hfm_add_swap_middle M (classic : h_classical) (HM : hs_model M)
  (cert : hfg_add_laws) a b x c z :
  hfg_add M a b x -> hfg_add M x c z ->
  exists y, hfg_add M a c y /\ hfg_add M y b z.
Proof.
  intros Habx Hxcz.
  destruct (proj1 (hfd_add_associative_exists M classic HM cert a b c z)
    (ex_intro _ x (conj Habx Hxcz))) as [w [Hbcw Hawz]].
  apply (proj2 (hfd_add_associative_exists M classic HM cert a c b z)).
  exists w. split; [exact (hfa_add_commute M classic HM cert b c w Hbcw)|exact Hawz].
Qed.

Definition hfm_left_successor_template :=
  All (All (Imp (h_full_nat_mul_formula (Var 3) (Var 2) (Var 1))
    (Imp (h_full_nat_add_formula (Var 1) (Var 2) (Var 0))
      (h_full_nat_mul_formula (Var 4) (Var 2) (Var 0))))).

Theorem hfm_left_successor_definable M (classic : h_classical) a s :
  hfn_definable M (fun b => forall r c, hfg_mul M a b r ->
    hfg_add M r b c -> hfg_mul M s b c).
Proof.
  exists hfm_left_successor_template, (fun i => match i with 0 => a | _ => s end). split.
  - unfold hfm_left_successor_template. cbn [formula_wf].
    repeat rewrite hfm_mul_formula_language by reflexivity.
    rewrite hfa_add_formula_language by reflexivity. reflexivity.
  - intro b. unfold hfm_left_successor_template. hfm_denote M classic. reflexivity.
Qed.

Theorem hfm_mul_left_successor M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) a s b r c :
  hss_successor M a s -> hfg_mul M a b r -> hfg_add M r b c -> hfg_mul M s b c.
Proof.
  intro Has.
  assert (Hall : forall b, hss_nat M b -> forall r c,
    hfg_mul M a b r -> hfg_add M r b c -> hfg_mul M s b c).
  { apply (hfn_definable_induction M classic HM _ (hfm_left_successor_definable M classic a s)).
    - intros z Hz Hz0 r0 c0 Hmul Hsum.
      pose proof (proj1 (hfg_mul_naturals M classic HM a z r0 Hmul)) as Ha.
      pose proof (proj1 (hfg_mul_zero M classic mul_cert HM a z r0 Ha Hz0) Hmul) as Hr0.
      pose proof (proj1 (hfg_add_zero M classic add_cert HM r0 z c0
        (hsn_empty_natural M classic HM r0 Hr0) Hz0) Hsum) as Ecr.
      apply (proj2 (hfg_mul_zero M classic mul_cert HM s z c0
        (hss_nat_successor M classic HM a s Ha Has) Hz0)).
      exact (hsn_numeral_proper M classic HM 0 r0 c0 (hs_model_symmetric M HM c0 r0 Ecr) Hr0).
    - intros n t Hn Ht Hnt IH r0 c0 Hmul Hsum.
      destruct (proj1 (hfg_mul_successor M classic mul_cert HM a n t r0 Hnt) Hmul)
        as [u [Haun Huar]].
      destruct (proj1 (hfg_add_successor M classic add_cert HM r0 n t c0 Hnt) Hsum)
        as [v [Hrnv Hvc]].
      destruct (hfm_add_swap_middle M classic HM add_cert u a r0 n v Huar Hrnv)
        as [x [Hunx Hxav]].
      apply (proj2 (hfg_mul_successor M classic mul_cert HM s n t c0 Hnt)).
      exists x. split; [exact (IH u x Haun Hunx)|].
      apply (proj2 (hfg_add_successor M classic add_cert HM x a s c0 Has)).
      exists v. exact (conj Hxav Hvc). }
  intros Hmul Hsum. exact (Hall b
    (proj1 (proj2 (hfg_mul_naturals M classic HM a b r Hmul))) r c Hmul Hsum).
Qed.

Definition hfm_commutative_template :=
  All (Imp (h_full_nat_mul_formula (Var 2) (Var 1) (Var 0))
    (h_full_nat_mul_formula (Var 1) (Var 2) (Var 0))).

Theorem hfm_commutative_definable M (classic : h_classical) a :
  hfn_definable M (fun b => forall c, hfg_mul M a b c -> hfg_mul M b a c).
Proof.
  exists hfm_commutative_template, (fun _ => a). split.
  - unfold hfm_commutative_template. cbn [formula_wf].
    repeat rewrite hfm_mul_formula_language by reflexivity. reflexivity.
  - intro b. unfold hfm_commutative_template. hfm_denote M classic. reflexivity.
Qed.

Theorem hfm_mul_commute M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) a b c :
  hfg_mul M a b c -> hfg_mul M b a c.
Proof.
  assert (Hall : forall b, hss_nat M b -> forall c, hfg_mul M a b c -> hfg_mul M b a c).
  { apply (hfn_definable_induction M classic HM _ (hfm_commutative_definable M classic a)).
    - intros z Hz Hz0 c0 Hmul.
      pose proof (proj1 (hfg_mul_naturals M classic HM a z c0 Hmul)) as Ha.
      apply (proj2 (hfm_mul_left_zero M classic HM add_cert mul_cert z a c0 Hz0 Ha)).
      exact (proj1 (hfg_mul_zero M classic mul_cert HM a z c0 Ha Hz0) Hmul).
    - intros n s Hn Hs Hns IH c0 Hmul.
      destruct (proj1 (hfg_mul_successor M classic mul_cert HM a n s c0 Hns) Hmul)
        as [r [Hanr Hrac]].
      exact (hfm_mul_left_successor M classic HM add_cert mul_cert n s a r c0 Hns (IH r Hanr) Hrac). }
  intro Hmul. apply (Hall b); [|exact Hmul].
  exact (proj1 (proj2 (hfg_mul_naturals M classic HM a b c Hmul))).
Qed.

Theorem hfm_mul_commutative M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) a b c :
  hfg_mul M a b c <-> hfg_mul M b a c.
Proof. split; apply (hfm_mul_commute M classic HM add_cert mul_cert). Qed.

Theorem hfm_mul_left_successor_iff M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) a s b c :
  hss_successor M a s ->
  (hfg_mul M s b c <-> exists r, hfg_mul M a b r /\ hfg_add M r b c).
Proof.
  intro Has. rewrite (hfm_mul_commutative M classic HM add_cert mul_cert s b c),
    (hfg_mul_successor M classic mul_cert HM b a s c Has).
  split; intros [r [Hr Hrc]]; exists r; split; [|exact Hrc| |exact Hrc];
    apply (hfm_mul_commute M classic HM add_cert mul_cert); exact Hr.
Qed.

Definition hfm_distributive_template :=
  All (All (Imp (h_full_nat_add_formula (Var 4) (Var 2) (Var 1))
    (Iff (h_full_nat_mul_formula (Var 3) (Var 1) (Var 0))
      (Ex (Ex (And (h_full_nat_mul_formula (Var 5) (Var 6) (Var 1))
        (And (h_full_nat_mul_formula (Var 5) (Var 4) (Var 0))
          (h_full_nat_add_formula (Var 1) (Var 0) (Var 2))))))))).

Theorem hfm_distributive_definable M (classic : h_classical) a b :
  hfn_definable M (fun c => forall t z, hfg_add M b c t ->
    (hfg_mul M a t z <-> exists u v,
      hfg_mul M a b u /\ hfg_mul M a c v /\ hfg_add M u v z)).
Proof.
  exists hfm_distributive_template, (fun i => match i with 0 => a | _ => b end). split.
  - unfold hfm_distributive_template. cbn [formula_wf Iff Ex And].
    repeat rewrite hfm_mul_formula_language by reflexivity.
    repeat rewrite hfa_add_formula_language by reflexivity. reflexivity.
  - intro c. unfold hfm_distributive_template. hfm_denote M classic. reflexivity.
Qed.

Theorem hfm_mul_distributive M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) a b c t z :
  hss_nat M a -> hfg_add M b c t ->
  (hfg_mul M a t z <-> exists u v,
    hfg_mul M a b u /\ hfg_mul M a c v /\ hfg_add M u v z).
Proof.
  intro Ha.
  assert (Hall : forall c, hss_nat M c -> forall t z, hfg_add M b c t ->
    (hfg_mul M a t z <-> exists u v,
      hfg_mul M a b u /\ hfg_mul M a c v /\ hfg_add M u v z)).
  { apply (hfn_definable_induction M classic HM _ (hfm_distributive_definable M classic a b)).
    - intros e He He0 t0 z0 Hbet.
      pose proof (proj1 (hfg_add_naturals M classic HM b e t0 Hbet)) as Hb.
      pose proof (proj1 (hfg_add_zero M classic add_cert HM b e t0 Hb He0) Hbet) as Etb.
      split.
      + intro Hatz. exists z0, e. split.
        * exact (proj1 (hfg_mul_proper M classic HM a a t0 b z0 z0
            (hs_model_reflexive M HM a) Etb (hs_model_reflexive M HM z0)) Hatz).
        * split; [exact (proj2 (hfg_mul_zero M classic mul_cert HM a e e Ha He0) He0)|].
          exact (proj2 (hfg_add_zero M classic add_cert HM z0 e z0
            (proj2 (proj2 (hfg_mul_naturals M classic HM a t0 z0 Hatz))) He0)
            (hs_model_reflexive M HM z0)).
      + intros [u [v [Habu [Haev Huvz]]]].
        pose proof (proj1 (hfg_mul_zero M classic mul_cert HM a e v Ha He0) Haev) as Hv0.
        pose proof (proj1 (hfg_add_zero M classic add_cert HM u v z0
          (proj2 (proj2 (hfg_mul_naturals M classic HM a b u Habu))) Hv0) Huvz) as Ezu.
        exact (proj1 (hfg_mul_proper M classic HM a a b t0 u z0
          (hs_model_reflexive M HM a) (hs_model_symmetric M HM t0 b Etb)
          (hs_model_symmetric M HM z0 u Ezu)) Habu).
    - intros n s Hn Hs Hns IH t0 z0 Hbst.
      destruct (proj1 (hfg_add_successor M classic add_cert HM b n s t0 Hns) Hbst)
        as [q [Hbnq Hqt]].
      split.
      + intro Hatz.
        destruct (proj1 (hfg_mul_successor M classic mul_cert HM a q t0 z0 Hqt) Hatz)
          as [r [Haqr Hraz]].
        destruct (proj1 (IH q r Hbnq) Haqr) as [u [v [Habu [Hanv Huvr]]]].
        destruct (proj1 (hfd_add_associative_exists M classic HM add_cert u v a z0)
          (ex_intro _ r (conj Huvr Hraz))) as [w [Hvaw Huwz]].
        exists u, w. split; [exact Habu|]. split; [|exact Huwz].
        apply (proj2 (hfg_mul_successor M classic mul_cert HM a n s w Hns)).
        exists v. exact (conj Hanv Hvaw).
      + intros [u [w [Habu [Hasw Huwz]]]].
        destruct (proj1 (hfg_mul_successor M classic mul_cert HM a n s w Hns) Hasw)
          as [v [Hanv Hvaw]].
        destruct (proj2 (hfd_add_associative_exists M classic HM add_cert u v a z0)
          (ex_intro _ w (conj Hvaw Huwz))) as [r [Huvr Hraz]].
        apply (proj2 (hfg_mul_successor M classic mul_cert HM a q t0 z0 Hqt)).
        exists r. split; [|exact Hraz].
        apply (proj2 (IH q r Hbnq)). exists u, v. exact (conj Habu (conj Hanv Huvr)). }
  intro Hbct. apply (Hall c); [|exact Hbct].
  exact (proj1 (proj2 (hfg_add_naturals M classic HM b c t Hbct))).
Qed.

Definition hfm_decreasing_template :=
  All (All (Imp (h_full_nat_mul_formula (Var 3) (Var 2) (Var 1))
    (Imp (hfa_le_formula (Var 0) (Var 2))
      (Ex (And (hfa_le_formula (Var 0) (Var 2))
        (h_full_nat_mul_formula (Var 4) (Var 1) (Var 0))))))).

Theorem hfm_decreasing_definable M (classic : h_classical) a :
  hfn_definable M (fun b => forall c j, hfg_mul M a b c -> hfa_le M j b ->
    exists v, hfa_le M v c /\ hfg_mul M a j v).
Proof.
  exists hfm_decreasing_template, (fun _ => a). split.
  - unfold hfm_decreasing_template, hfa_le_formula. cbn [formula_wf Ex And Or mem].
    repeat rewrite hfm_mul_formula_language by reflexivity. reflexivity.
  - intro b. unfold hfm_decreasing_template. hfm_denote M classic. reflexivity.
Qed.

Theorem hfm_mul_right_decreasing M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) a b c j :
  hfg_mul M a b c -> hfa_le M j b ->
  exists v, hfa_le M v c /\ hfg_mul M a j v.
Proof.
  assert (Hall : forall b, hss_nat M b -> forall c j, hfg_mul M a b c -> hfa_le M j b ->
    exists v, hfa_le M v c /\ hfg_mul M a j v).
  { apply (hfn_definable_induction M classic HM _ (hfm_decreasing_definable M classic a)).
    - intros e He He0 c0 j0 Hmul Hje. exists c0. split; [apply hfd_le_refl, HM|].
      exact (proj1 (hfg_mul_proper M classic HM a a e j0 c0 c0
        (hs_model_reflexive M HM a)
        (hsn_numeral_unique M classic HM 0 e j0 He0 (hfd_le_zero M classic HM j0 e He0 Hje))
        (hs_model_reflexive M HM c0)) Hmul).
    - intros n s Hn Hs Hns IH c0 j0 Hmul Hjs.
      apply (proj1 (hfd_successor_order M classic HM j0 n s Hns)) in Hjs.
      destruct Hjs as [Hjn|Ejs].
      + destruct (proj1 (hfg_mul_successor M classic mul_cert HM a n s c0 Hns) Hmul)
          as [r [Hanr Hrac]].
        destruct (IH r j0 Hanr Hjn) as [v [Hvr Hajv]].
        exists v. split; [|exact Hajv].
        exact (hfd_le_trans M classic HM v r c0
          (proj2 (proj2 (hfg_mul_naturals M classic HM a s c0 Hmul))) Hvr
          (proj1 (hfd_add_bounds M classic HM add_cert r a c0 Hrac))).
      + exists c0. split; [apply hfd_le_refl, HM|].
        exact (proj1 (hfg_mul_proper M classic HM a a s j0 c0 c0
          (hs_model_reflexive M HM a) (hs_model_symmetric M HM j0 s Ejs)
          (hs_model_reflexive M HM c0)) Hmul). }
  intros Hmul Hjb. apply (Hall b); [|exact Hmul|exact Hjb].
  exact (proj1 (proj2 (hfg_mul_naturals M classic HM a b c Hmul))).
Qed.

Theorem hfm_mul_decreasing M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) a b c a' b' :
  hfg_mul M a b c -> hfa_le M a' a -> hfa_le M b' b ->
  exists c', hfa_le M c' c /\ hfg_mul M a' b' c'.
Proof.
  intros Hmul Haa Hbb.
  destruct (hfm_mul_right_decreasing M classic HM add_cert mul_cert b a c a'
    (hfm_mul_commute M classic HM add_cert mul_cert a b c Hmul) Haa) as [r [Hrc Hbar]].
  destruct (hfm_mul_right_decreasing M classic HM add_cert mul_cert a' b r b'
    (hfm_mul_commute M classic HM add_cert mul_cert b a' r Hbar) Hbb) as [c' [Hcr Hab]].
  exists c'. split; [|exact Hab].
  exact (hfd_le_trans M classic HM c' r c
    (proj2 (proj2 (hfg_mul_naturals M classic HM a b c Hmul))) Hcr Hrc).
Qed.

Theorem hfs_multiplication_laws M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) anchor Hanchor :
  sum_mul_laws (hfs_natural_structure M anchor Hanchor).
Proof.
  constructor.
  - intros [a Ha] [z Hz] [c Hc] Hz0. exact (hfg_mul_zero M classic mul_cert HM a z c Ha Hz0).
  - intros [a Ha] [b Hb] [c Hc]. exact (hfm_mul_commutative M classic HM add_cert mul_cert a b c).
  - intros [a Ha] [b Hb] [c Hc] [t Ht] [z Hz] Hbct.
    cbn [er_multiplication er_addition hfs_natural_structure proj1_sig] in *.
    rewrite (hfm_mul_distributive M classic HM add_cert mul_cert a b c t z Ha Hbct).
    split.
    + intros [u [v [Habu [Hacv Huvz]]]].
      exists (exist _ u (proj2 (proj2 (hfg_mul_naturals M classic HM a b u Habu)))),
        (exist _ v (proj2 (proj2 (hfg_mul_naturals M classic HM a c v Hacv)))).
      exact (conj Habu (conj Hacv Huvz)).
    + intros [[u Hu] [[v Hv] [Habu [Hacv Huvz]]]].
      exists u, v. exact (conj Habu (conj Hacv Huvz)).
  - intros [a Ha] [b Hb] [c Hc]. exact (hfm_mul_nonzero_bound M classic HM add_cert mul_cert a b c).
  - intros [a Ha] [b Hb] [c Hc] [a' Ha'] [b' Hb'] Hmul Haa Hbb.
    destruct (hfm_mul_decreasing M classic HM add_cert mul_cert a b c a' b' Hmul Haa Hbb)
      as [c' [Hcc Hmul']].
    exists (exist _ c' (proj2 (proj2 (hfg_mul_naturals M classic HM a' b' c' Hmul')))).
    exact (conj Hcc Hmul').
  - intros [a Ha] [n Hn] [b Hb] [c Hc] Hnb.
    cbn [er_multiplication er_addition er_successor hfs_natural_structure proj1_sig] in *.
    rewrite (hfg_mul_successor M classic mul_cert HM a n b c Hnb). split.
    + intros [r [Hanr Hrac]].
      exists (exist _ r (proj2 (proj2 (hfg_mul_naturals M classic HM a n r Hanr)))).
      exact (conj Hanr Hrac).
    + intros [[r Hr] [Hanr Hrac]]. exists r. exact (conj Hanr Hrac).
Qed.

Print Assumptions hfm_mul_left_zero.
Print Assumptions hfm_mul_left_successor_iff.
Print Assumptions hfm_mul_commutative.
Print Assumptions hfm_mul_distributive.
Print Assumptions hfm_mul_decreasing.
Print Assumptions hfs_multiplication_laws.
