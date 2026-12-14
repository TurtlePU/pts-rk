(** The exact full-NAT templates in a choice-free relational H model.
    The functional cover transports the existing native arithmetic proofs;
    it does not supply or assume new arithmetic axioms. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories HInterpretation HOrdinalGraphs
  EARelationalSemantics EARelationalModelLaws HRelationalSemantics HRelationalCover
  HRelationalNaturalClosure HSetoidSemantics HSetoidFacts HSetoidScopedSemantics
  HFullNatGraphs.
Import ListNotations.
Unset Implicit Arguments.

Definition hra_three M (a b c : er_carrier M) i := match i with 0 => a | 1 => b | _ => c end.
Definition hra_empty M a := er_formula_denote M (fun _ => a) (empty (Var 0)).
Definition hra_successor M a b := er_formula_denote M (hrn_pair M a b) (successor (Var 0) (Var 1)).
Definition hra_one M a := er_formula_denote M (fun _ => a) h_full_nat_one_template.
Definition hra_add M a b c := er_formula_denote M (hra_three M a b c) h_full_nat_add_template.
Definition hra_mul M a b c := er_formula_denote M (hra_three M a b c) h_full_nat_mul_template.
Definition hra_exp M a b := er_formula_denote M (hrn_pair M a b) h_full_nat_exp_template.

Section Cover.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : hr_model M).
Let A := hr_algebra M HM.
Let Cover := hrc_structure M.

Lemma hra_cover_single p o a : formula_wf TH p = true -> scoped 1 p = true ->
  hrc_value M o a ->
  (hs_formula_denote Cover (fun _ => o) p <-> er_formula_denote M (fun _ => a) p).
Proof.
  intros Hp Hs Ho. apply (hrc_formula_denote M A p Hp 1 _ _ Hs). intros i Hi. exact Ho.
Qed.

Lemma hra_cover_pair p o u a b : formula_wf TH p = true -> scoped 2 p = true ->
  hrc_value M o a -> hrc_value M u b ->
  (hs_formula_denote Cover (fun i => match i with 0 => o | _ => u end) p <->
    er_formula_denote M (hrn_pair M a b) p).
Proof.
  intros Hp Hs Ho Hu. apply (hrc_formula_denote M A p Hp 2 _ _ Hs).
  intros [|i] Hi; cbn [hrn_pair]; assumption.
Qed.

Lemma hra_cover_template1 p o a : formula_wf TH p = true -> scoped 1 p = true ->
  hrc_value M o a -> (hs_template_denote Cover [o] p <-> er_formula_denote M (fun _ => a) p).
Proof.
  intros Hp Hs Ho. apply (hrc_formula_denote M A p Hp 1 _ _ Hs).
  intros [|i] Hi; cbn [hs_slots nth]; [exact Ho|lia].
Qed.

Lemma hra_cover_template2 p o u a b : formula_wf TH p = true -> scoped 2 p = true ->
  hrc_value M o a -> hrc_value M u b ->
  (hs_template_denote Cover [o;u] p <-> er_formula_denote M (hrn_pair M a b) p).
Proof.
  intros Hp Hs Ho Hu. apply (hrc_formula_denote M A p Hp 2 _ _ Hs).
  intros [|[|i]] Hi; cbn [hs_slots nth hrn_pair]; [exact Ho|exact Hu|lia].
Qed.

Lemma hra_cover_template3 p o u v a b c : formula_wf TH p = true -> scoped 3 p = true ->
  hrc_value M o a -> hrc_value M u b -> hrc_value M v c ->
  (hs_template_denote Cover [o;u;v] p <-> er_formula_denote M (hra_three M a b c) p).
Proof.
  intros Hp Hs Ho Hu Hv. apply (hrc_formula_denote M A p Hp 3 _ _ Hs).
  intros [|[|[|i]]] Hi; cbn [hs_slots nth hra_three]; [exact Ho|exact Hu|exact Hv|lia].
Qed.

Theorem hra_cover_equal o u a b : hrc_value M o a -> hrc_value M u b ->
  (hs_equality Cover o u <-> er_equality M a b).
Proof.
  intros Ho Hu. split.
  - intros [x [y [Hx [Hy E]]]]. exact (er_eq_trans M A a x b
      (hrc_value_unique M A o a x Ho Hx)
      (er_eq_trans M A x y b E (hrc_value_unique M A u y b Hy Hu))).
  - intro E. exists a,b. auto.
Qed.

Theorem hra_cover_member o u a b : hrc_value M o a -> hrc_value M u b ->
  (hs_membership Cover o u <-> er_order M a b).
Proof.
  intros Ho Hu. split.
  - intros [x [y [Hx [Hy H]]]]. exact (proj1 (er_order_proper M A x a y b
      (hrc_value_unique M A o x a Hx Ho) (hrc_value_unique M A u y b Hy Hu)) H).
  - intro H. exists a,b. auto.
Qed.

Theorem hra_cover_natural o a : hrc_value M o a -> (hss_nat Cover o <-> hrn_natural M a).
Proof.
  intro Ho. rewrite <- (hss_nat_template_denote Cover classic (fun _ => o)).
  exact (hra_cover_single h_nat_template o a h_nat_template_language h_nat_template_scoped Ho).
Qed.

Theorem hra_cover_empty o a : hrc_value M o a -> (hss_empty Cover o <-> hra_empty M a).
Proof.
  intro Ho. rewrite <- (hss_empty_denote Cover (fun _ => o) (Var 0)).
  exact (hra_cover_single (empty (Var 0)) o a eq_refl eq_refl Ho).
Qed.

Theorem hra_cover_successor o u a b : hrc_value M o a -> hrc_value M u b ->
  (hss_successor Cover o u <-> hra_successor M a b).
Proof.
  intros Ho Hu. rewrite <- (hss_successor_denote Cover classic
    (fun i => match i with 0 => o | _ => u end) (Var 0) (Var 1)).
  exact (hra_cover_pair (successor (Var 0) (Var 1)) o u a b eq_refl eq_refl Ho Hu).
Qed.

Theorem hra_cover_one o a : hrc_value M o a -> (hfg_one Cover o <-> hra_one M a).
Proof.
  intro Ho. apply hra_cover_template1; [exact h_full_nat_one_template_language|exact h_full_nat_one_template_scoped|exact Ho].
Qed.
Theorem hra_cover_add o u v a b c : hrc_value M o a -> hrc_value M u b -> hrc_value M v c ->
  (hfg_add Cover o u v <-> hra_add M a b c).
Proof.
  intros Ho Hu Hv. apply hra_cover_template3;
    [exact h_full_nat_add_template_language|exact h_full_nat_add_template_scoped|exact Ho|exact Hu|exact Hv].
Qed.
Theorem hra_cover_mul o u v a b c : hrc_value M o a -> hrc_value M u b -> hrc_value M v c ->
  (hfg_mul Cover o u v <-> hra_mul M a b c).
Proof.
  intros Ho Hu Hv. apply hra_cover_template3;
    [exact h_full_nat_mul_template_language|exact h_full_nat_mul_template_scoped|exact Ho|exact Hu|exact Hv].
Qed.
Theorem hra_cover_exp o u a b : hrc_value M o a -> hrc_value M u b ->
  (hfg_exp Cover o u <-> hra_exp M a b).
Proof.
  intros Ho Hu. apply hra_cover_template2;
    [exact h_full_nat_exp_template_language|exact h_full_nat_exp_template_scoped|exact Ho|exact Hu].
Qed.

Theorem hra_add_proper a a' b b' c c' : er_equality M a a' -> er_equality M b b' -> er_equality M c c' ->
  (hra_add M a b c <-> hra_add M a' b' c').
Proof. intros Ea Eb Ec. apply er_formula_valuation_proper; [exact A|]. intros [|[|i]]; assumption. Qed.
Theorem hra_mul_proper a a' b b' c c' : er_equality M a a' -> er_equality M b b' -> er_equality M c c' ->
  (hra_mul M a b c <-> hra_mul M a' b' c').
Proof. intros Ea Eb Ec. apply er_formula_valuation_proper; [exact A|]. intros [|[|i]]; assumption. Qed.
Theorem hra_exp_proper a a' b b' : er_equality M a a' -> er_equality M b b' ->
  (hra_exp M a b <-> hra_exp M a' b').
Proof. intros Ea Eb. apply er_formula_valuation_proper; [exact A|]. intros [|i]; assumption. Qed.
Theorem hra_empty_proper a b : er_equality M a b -> (hra_empty M a <-> hra_empty M b).
Proof. intro E. apply er_formula_valuation_proper; [exact A|]. intro i. exact E. Qed.
Theorem hra_successor_proper a a' b b' : er_equality M a a' -> er_equality M b b' ->
  (hra_successor M a b <-> hra_successor M a' b').
Proof. intros Ea Eb. apply er_formula_valuation_proper; [exact A|]. intros [|i]; assumption. Qed.

End Cover.
Print Assumptions hra_cover_add.
Print Assumptions hra_cover_mul.
Print Assumptions hra_cover_exp.
Print Assumptions hra_add_proper.
Print Assumptions hra_successor_proper.
