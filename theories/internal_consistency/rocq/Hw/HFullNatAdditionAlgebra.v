(** Addition algebra on all actual natural ordinals, including a final one.
    Each induction predicate is witnessed by a displayed first-order H
    formula. The only arithmetic input is the exact addition proof record. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation HOrdinalGraphs
  HSetSemantics HSetoidSemantics HSetoidFacts HSetoidScopedSemantics HSetoidRankCore HSetoidCardinalSets
  HNativeLaws HStandardNumerals HFullNatInduction
  HFullNatGraphs HFullNatGraphLaws HFullNatProper HSetoidDenoteTactics.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Local Opaque h_full_nat_add_template.
Local Opaque hs_formula_denote.

Definition hfa_le M a b := hs_membership M a b \/ hs_equality M a b.
Definition hfa_le_formula a b := Or (mem a b) (Eq a b).

Theorem hfa_add_formula_language a b c :
  term_wf TH a = true -> term_wf TH b = true -> term_wf TH c = true ->
  formula_wf TH (h_full_nat_add_formula a b c) = true.
Proof.
  intros Ha Hb Hc. unfold h_full_nat_add_formula. apply h_instance_language;
    [apply h_full_nat_add_template_language|repeat constructor; assumption].
Qed.
Theorem hfa_nat_formula_language a : term_wf TH a = true -> formula_wf TH (hfg_nat_formula a) = true.
Proof. intro Ha. unfold hfg_nat_formula. apply language_instantiate1; [apply h_nat_template_language|exact Ha]. Qed.

Theorem hfa_le_formula_denote M (classic : h_classical) rho a b :
  hs_formula_denote M rho (hfa_le_formula a b) <->
  hfa_le M (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof. unfold hfa_le_formula, hfa_le. rewrite (hss_denote_or M classic), hss_denote_mem, hss_denote_eq. reflexivity. Qed.

Ltac hfa_denote_atoms M classic :=
  first [progress setoid_rewrite (hfg_add_formula_denote M)
    |progress setoid_rewrite (hfg_nat_formula_denote M classic)
    |progress setoid_rewrite (hfa_le_formula_denote M classic)
    |progress setoid_rewrite (hss_successor_denote M classic)
    |progress setoid_rewrite hss_empty_denote].

Ltac hfa_denote M classic :=
  hss_denote_with M classic ltac:(hfa_denote_atoms M classic).

Theorem hfa_add_proper M (classic : h_classical) (HM : hs_model M) a a' b b' c c' :
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M c c' ->
  (hfg_add M a b c <-> hfg_add M a' b' c').
Proof. exact (hfg_add_proper M classic HM a a' b b' c c'). Qed.

Local Opaque hfg_add h_full_nat_add_formula hfg_nat_formula.

Definition hfa_functional_template :=
  All (All (Imp (h_full_nat_add_formula (Var 3) (Var 2) (Var 1))
    (Imp (h_full_nat_add_formula (Var 3) (Var 2) (Var 0)) (Eq (Var 1) (Var 0))))).

Theorem hfa_functional_definable M (classic : h_classical) a :
  hfn_definable M (fun b => forall c d, hfg_add M a b c -> hfg_add M a b d -> hs_equality M c d).
Proof.
  exists hfa_functional_template, (fun _ => a). split.
  - unfold hfa_functional_template. cbn [formula_wf].
    repeat rewrite hfa_add_formula_language by reflexivity. reflexivity.
  - intro b. unfold hfa_functional_template. hfa_denote M classic. reflexivity.
Qed.

Theorem hfa_add_functional M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c d :
  hfg_add M a b c -> hfg_add M a b d -> hs_equality M c d.
Proof.
  assert (Hall : forall b, hss_nat M b -> forall c d,
    hfg_add M a b c -> hfg_add M a b d -> hs_equality M c d).
  { apply (hfn_definable_induction M classic HM _ (hfa_functional_definable M classic a)).
    - intros z Hz Hz0 c0 d0 Hc Hd.
      pose proof (proj1 (hfg_add_naturals M classic HM a z c0 Hc)) as Ha.
      pose proof (proj1 (hfg_add_zero M classic cert HM a z c0 Ha Hz0) Hc) as Eca.
      pose proof (proj1 (hfg_add_zero M classic cert HM a z d0 Ha Hz0) Hd) as Eda.
      exact (hs_model_transitive M HM c0 a d0 Eca (hs_model_symmetric M HM d0 a Eda)).
    - intros n s Hn Hs Hns IH c0 d0 Hc Hd.
      destruct (proj1 (hfg_add_successor M classic cert HM a n s c0 Hns) Hc) as [r [Hr Hrc]].
      destruct (proj1 (hfg_add_successor M classic cert HM a n s d0 Hns) Hd) as [t [Ht Htd]].
      apply (hss_successor_unique M classic HM t c0 d0); [|exact Htd].
      exact (hsn_successor_proper M classic HM r t c0 c0 (IH r t Hr Ht)
        (hs_model_reflexive M HM c0) Hrc). }
  intros Hc Hd. apply (Hall b); [|exact Hc|exact Hd].
  exact (proj1 (proj2 (hfg_add_naturals M classic HM a b c Hc))).
Qed.

Definition hfa_left_zero_template := h_full_nat_add_formula (Var 1) (Var 0) (Var 0).

Theorem hfa_left_zero_definable M (classic : h_classical) z :
  hfn_definable M (fun b => hfg_add M z b b).
Proof.
  exists hfa_left_zero_template, (fun _ => z). split.
  - apply hfa_add_formula_language; reflexivity.
  - intro b. unfold hfa_left_zero_template. hfa_denote M classic. reflexivity.
Qed.

Theorem hfa_add_left_zero_value M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) z b :
  hss_empty M z -> hss_nat M b -> hfg_add M z b b.
Proof.
  intros Hz. apply (hfn_definable_induction M classic HM _ (hfa_left_zero_definable M classic z)).
  - intros e He He0. apply (proj2 (hfg_add_zero M classic cert HM z e e
      (hsn_empty_natural M classic HM z Hz) He0)).
    exact (hsn_numeral_unique M classic HM 0 e z He0 Hz).
  - intros n s Hn Hs Hns IH. apply (proj2 (hfg_add_successor M classic cert HM z n s s Hns)).
    exists n. auto.
Qed.

Theorem hfa_add_left_zero M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) z b c :
  hfg_add M z b c -> hss_empty M z -> hs_equality M c b.
Proof.
  intros Hsum Hz. apply (hfa_add_functional M classic HM cert z b c b Hsum).
  apply (hfa_add_left_zero_value M classic HM cert z b Hz).
  exact (proj1 (proj2 (hfg_add_naturals M classic HM z b c Hsum))).
Qed.

Definition hfa_left_successor_template :=
  All (All (Imp (h_full_nat_add_formula (Var 3) (Var 2) (Var 1))
    (Imp (successor (Var 1) (Var 0)) (h_full_nat_add_formula (Var 4) (Var 2) (Var 0))))).

Theorem hfa_left_successor_definable M (classic : h_classical) a s :
  hfn_definable M (fun b => forall c v, hfg_add M a b c -> hss_successor M c v -> hfg_add M s b v).
Proof.
  exists hfa_left_successor_template, (fun i => match i with 0 => a | _ => s end). split.
  - unfold hfa_left_successor_template. cbn [formula_wf].
    repeat rewrite hfa_add_formula_language by reflexivity. reflexivity.
  - intro b. unfold hfa_left_successor_template. hfa_denote M classic. reflexivity.
Qed.

Theorem hfa_add_left_successor M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a s b c v :
  hss_successor M a s -> hfg_add M a b c -> hss_successor M c v -> hfg_add M s b v.
Proof.
  intro Has.
  assert (Hall : forall b, hss_nat M b -> forall c v,
    hfg_add M a b c -> hss_successor M c v -> hfg_add M s b v).
  { apply (hfn_definable_induction M classic HM _ (hfa_left_successor_definable M classic a s)).
    - intros z Hz Hz0 c0 v0 Hsum Hcv.
      pose proof (proj1 (hfg_add_naturals M classic HM a z c0 Hsum)) as Ha.
      pose proof (proj1 (hfg_add_zero M classic cert HM a z c0 Ha Hz0) Hsum) as Eca.
      pose proof (hsn_successor_proper M classic HM c0 a v0 v0 Eca
        (hs_model_reflexive M HM v0) Hcv) as Hav.
      apply (proj2 (hfg_add_zero M classic cert HM s z v0
        (hss_nat_successor M classic HM a s Ha Has) Hz0)).
      exact (hss_successor_unique M classic HM a v0 s Hav Has).
    - intros n b0 Hn Hb Hnb IH c0 v0 Hsum Hcv.
      destruct (proj1 (hfg_add_successor M classic cert HM a n b0 c0 Hnb) Hsum) as [r [Hr Hrc]].
      apply (proj2 (hfg_add_successor M classic cert HM s n b0 v0 Hnb)).
      exists c0. split; [exact (IH r c0 Hr Hrc)|exact Hcv]. }
  intros Hsum Hcv. exact (Hall b
    (proj1 (proj2 (hfg_add_naturals M classic HM a b c Hsum))) c v Hsum Hcv).
Qed.

Definition hfa_commutative_template :=
  All (Imp (h_full_nat_add_formula (Var 2) (Var 1) (Var 0))
    (h_full_nat_add_formula (Var 1) (Var 2) (Var 0))).

Theorem hfa_commutative_definable M (classic : h_classical) a :
  hfn_definable M (fun b => forall c, hfg_add M a b c -> hfg_add M b a c).
Proof.
  exists hfa_commutative_template, (fun _ => a). split.
  - unfold hfa_commutative_template. cbn [formula_wf].
    repeat rewrite hfa_add_formula_language by reflexivity. reflexivity.
  - intro b. unfold hfa_commutative_template. hfa_denote M classic. reflexivity.
Qed.

Theorem hfa_add_commute M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c : hfg_add M a b c -> hfg_add M b a c.
Proof.
  assert (Hall : forall b, hss_nat M b -> forall c, hfg_add M a b c -> hfg_add M b a c).
  { apply (hfn_definable_induction M classic HM _ (hfa_commutative_definable M classic a)).
    - intros z Hz Hz0 c0 Hsum.
      pose proof (proj1 (hfg_add_naturals M classic HM a z c0 Hsum)) as Ha.
      pose proof (proj1 (hfg_add_zero M classic cert HM a z c0 Ha Hz0) Hsum) as Eca.
      apply (proj1 (hfa_add_proper M classic HM z z a a a c0
        (hs_model_reflexive M HM z) (hs_model_reflexive M HM a)
        (hs_model_symmetric M HM c0 a Eca))).
      exact (hfa_add_left_zero_value M classic HM cert z a Hz0 Ha).
    - intros n s Hn Hs Hns IH c0 Hsum.
      destruct (proj1 (hfg_add_successor M classic cert HM a n s c0 Hns) Hsum) as [r [Hr Hrc]].
      exact (hfa_add_left_successor M classic HM cert n s a r c0 Hns (IH r Hr) Hrc). }
  intro Hsum. apply (Hall b); [|exact Hsum].
  exact (proj1 (proj2 (hfg_add_naturals M classic HM a b c Hsum))).
Qed.

Theorem hfa_add_commutative M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a b c : hfg_add M a b c <-> hfg_add M b a c.
Proof. split; apply (hfa_add_commute M classic HM cert). Qed.

Theorem hfa_add_left_successor_iff M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) a s b c : hss_successor M a s ->
  (hfg_add M s b c <-> exists r, hfg_add M a b r /\ hss_successor M r c).
Proof.
  intro Has. rewrite (hfa_add_commutative M classic HM cert s b c),
    (hfg_add_successor M classic cert HM b a s c Has).
  split; intros [r [Hr Hrc]]; exists r; split; [|exact Hrc| |exact Hrc];
    apply (hfa_add_commute M classic HM cert); exact Hr.
Qed.

Print Assumptions hfa_add_functional.
Print Assumptions hfa_add_left_zero_value.
Print Assumptions hfa_add_left_successor.
Print Assumptions hfa_add_commutative.
Print Assumptions hfa_add_left_successor_iff.
