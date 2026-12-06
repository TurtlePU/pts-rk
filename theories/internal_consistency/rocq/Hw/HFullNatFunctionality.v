(** Functionality of multiplication and exponentiation on every actual
    natural ordinal.  Induction is witnessed by the displayed H formulas. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Theories HOrdinalGraphs HSetSemantics HSetoidSemantics
  HSetoidFacts HSetoidScopedSemantics HStandardNumerals HFullNatInduction
  HFullNatGraphs HFullNatGraphLaws HFullNatProper HFullNatAdditionAlgebra.
Import ListNotations.
Unset Implicit Arguments.
Local Opaque h_full_nat_mul_template h_full_nat_exp_template hs_formula_denote.

Theorem hfm_mul_formula_language a b c :
  term_wf TH a = true -> term_wf TH b = true -> term_wf TH c = true ->
  formula_wf TH (h_full_nat_mul_formula a b c) = true.
Proof.
  intros Ha Hb Hc. unfold h_full_nat_mul_formula. apply h_instance_language;
    [apply h_full_nat_mul_template_language|repeat constructor; assumption].
Qed.
Theorem hfm_exp_formula_language a b :
  term_wf TH a = true -> term_wf TH b = true ->
  formula_wf TH (h_full_nat_exp_formula a b) = true.
Proof.
  intros Ha Hb. unfold h_full_nat_exp_formula. apply h_instance_language;
    [apply h_full_nat_exp_template_language|repeat constructor; assumption].
Qed.

Local Opaque hfg_mul hfg_exp h_full_nat_mul_formula h_full_nat_exp_formula.

Definition hfm_mul_functional_template :=
  All (All (Imp (h_full_nat_mul_formula (Var 3) (Var 2) (Var 1))
    (Imp (h_full_nat_mul_formula (Var 3) (Var 2) (Var 0)) (Eq (Var 1) (Var 0))))).
Definition hfm_exp_functional_template :=
  All (All (Imp (h_full_nat_exp_formula (Var 2) (Var 1))
    (Imp (h_full_nat_exp_formula (Var 2) (Var 0)) (Eq (Var 1) (Var 0))))).

Theorem hfm_mul_functional_definable M (classic : h_classical) a :
  hfn_definable M (fun b => forall c d, hfg_mul M a b c -> hfg_mul M a b d -> hs_equality M c d).
Proof.
  exists hfm_mul_functional_template, (fun _ => a). split.
  - unfold hfm_mul_functional_template. cbn [formula_wf].
    repeat rewrite hfm_mul_formula_language by reflexivity. reflexivity.
  - intro b. unfold hfm_mul_functional_template.
    repeat first [progress setoid_rewrite (hfg_mul_formula_denote M)
      |progress setoid_rewrite hss_denote_imp |progress setoid_rewrite hss_denote_all
      |progress setoid_rewrite hss_denote_eq].
    cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hfm_exp_functional_definable M (classic : h_classical) :
  hfn_definable M (fun b => forall c d, hfg_exp M b c -> hfg_exp M b d -> hs_equality M c d).
Proof.
  exists hfm_exp_functional_template, (fun _ => hs_default M). split.
  - unfold hfm_exp_functional_template. cbn [formula_wf].
    repeat rewrite hfm_exp_formula_language by reflexivity. reflexivity.
  - intro b. unfold hfm_exp_functional_template.
    repeat first [progress setoid_rewrite (hfg_exp_formula_denote M)
      |progress setoid_rewrite hss_denote_imp |progress setoid_rewrite hss_denote_all
      |progress setoid_rewrite hss_denote_eq].
    cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hfm_mul_functional M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws) a b c d :
  hfg_mul M a b c -> hfg_mul M a b d -> hs_equality M c d.
Proof.
  hfg_setoid M classic HM.
  assert (Hall : forall b, hss_nat M b -> forall c d,
    hfg_mul M a b c -> hfg_mul M a b d -> hs_equality M c d).
  { apply (hfn_definable_induction M classic HM _ (hfm_mul_functional_definable M classic a)).
    - intros z Hz Hz0 c0 d0 Hc Hd.
      pose proof (proj1 (hfg_mul_naturals M classic HM a z c0 Hc)) as Ha.
      exact (hsn_numeral_unique M classic HM 0 c0 d0
        (proj1 (hfg_mul_zero M classic mul_cert HM a z c0 Ha Hz0) Hc)
        (proj1 (hfg_mul_zero M classic mul_cert HM a z d0 Ha Hz0) Hd)).
    - intros n s Hn Hs Hns IH c0 d0 Hc Hd.
      destruct (proj1 (hfg_mul_successor M classic mul_cert HM a n s c0 Hns) Hc) as [r [Hr Hrc]].
      destruct (proj1 (hfg_mul_successor M classic mul_cert HM a n s d0 Hns) Hd) as [t [Ht Htd]].
      apply (hfa_add_functional M classic HM add_cert r a c0 d0 Hrc).
      now setoid_rewrite (IH r t Hr Ht). }
  intros Hc Hd. apply (Hall b); [|exact Hc|exact Hd].
  exact (proj1 (proj2 (hfg_mul_naturals M classic HM a b c Hc))).
Qed.

Theorem hfm_exp_functional M (classic : h_classical) (HM : hs_model M)
  (add_cert : hfg_add_laws) (exp_cert : hfg_exp_laws) b c d :
  hfg_exp M b c -> hfg_exp M b d -> hs_equality M c d.
Proof.
  hfg_setoid M classic HM.
  assert (Hall : forall b, hss_nat M b -> forall c d,
    hfg_exp M b c -> hfg_exp M b d -> hs_equality M c d).
  { apply (hfn_definable_induction M classic HM _ (hfm_exp_functional_definable M classic)).
    - intros z Hz Hz0 c0 d0 Hc Hd.
      apply (hsn_numeral_unique M classic HM 1 c0 d0).
      + exact (proj1 (hfg_one_adequate M classic c0)
          (proj1 (hfg_exp_zero M classic exp_cert HM z c0 Hz0) Hc)).
      + exact (proj1 (hfg_one_adequate M classic d0)
          (proj1 (hfg_exp_zero M classic exp_cert HM z d0 Hz0) Hd)).
    - intros n s Hn Hs Hns IH c0 d0 Hc Hd.
      destruct (proj1 (hfg_exp_successor M classic exp_cert HM n s c0 Hns) Hc) as [r [Hr Hrc]].
      destruct (proj1 (hfg_exp_successor M classic exp_cert HM n s d0 Hns) Hd) as [t [Ht Htd]].
      apply (hfa_add_functional M classic HM add_cert r r c0 d0 Hrc).
      now setoid_rewrite (IH r t Hr Ht). }
  intros Hc Hd. apply (Hall b); [|exact Hc|exact Hd].
  exact (proj1 (hfg_exp_naturals M classic HM b c Hc)).
Qed.

Print Assumptions hfm_mul_functional.
Print Assumptions hfm_exp_functional.
