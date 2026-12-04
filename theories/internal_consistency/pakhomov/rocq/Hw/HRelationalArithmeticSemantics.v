(** Predicate arithmetic on the exact relational H graphs.  The same
    carrier is used throughout; the literal Nat-minus-margin formula guards
    quantifiers.  No totality of these partial arithmetic graphs is assumed. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation
  HFullNatGraphs FullNATInterpretation EARelationalSemantics EARelationalModelLaws
  EASumSemantics SumRelationalSemantics HRelationalSemantics HRelationalNaturalClosure
  HRelationalArithmetic HRelationalArithmeticOperations HRelationalCover
  HSetoidSemantics HSetoidFacts HFiniteMarginSemantics.
Unset Implicit Arguments.

Definition hra_structure (M : ea_rel_structure) : ea_rel_structure :=
  {| er_carrier := er_carrier M;
     er_equality := er_equality M;
     er_zero := hra_empty M;
     er_successor := hra_successor M;
     er_exponent := hra_exp M;
     er_addition := hra_add M;
     er_multiplication := hra_mul M;
     er_order := hra_le M;
     er_default := er_default M |}.
Definition hra_domain M margin a := er_formula_denote M (fun _ => a) (h_nat_minus_template margin).

Section PredicateSemantics.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : hr_model M).
Let A := hr_algebra M HM.

Lemma hra_instantiate1_denote p rho t a : scoped 1 p = true -> er_term_denote M rho t a ->
  (er_formula_denote M rho (instantiate1 p t) <-> er_formula_denote M (fun _ => a) p).
Proof. intros Hp Ha. exact (eas_instantiate_domain M A p rho t a Hp Ha). Qed.

Lemma hra_instantiate2_denote p rho t u a b : scoped 2 p = true ->
  er_term_denote M rho t a -> er_term_denote M rho u b ->
  (er_formula_denote M rho (instantiate2 p t u) <-> er_formula_denote M (hrn_pair M a b) p).
Proof.
  intros Hp Ha Hb. unfold instantiate2.
  assert (E : subst (slots2 t u) p = subst (fun i => match i with 0 => t | _ => u end) p).
  { apply (subst_ext_scoped 2); [|exact Hp]. intros [|[|i]] Hi; try reflexivity; lia. }
  rewrite E. apply (er_formula_denote_subst M A rho (hrn_pair M a b)).
  intros [|i]; exact Ha || exact Hb.
Qed.

Lemma hra_instantiate3_denote p rho t u v a b c : scoped 3 p = true ->
  er_term_denote M rho t a -> er_term_denote M rho u b -> er_term_denote M rho v c ->
  (er_formula_denote M rho (instantiate3 p t u v) <-> er_formula_denote M (hra_three M a b c) p).
Proof.
  intros Hp Ha Hb Hc. unfold instantiate3.
  assert (E : subst (slots3 t u v) p = subst (fun i => match i with 0 => t | 1 => u | _ => v end) p).
  { apply (subst_ext_scoped 3); [|exact Hp]. intros [|[|[|i]]] Hi; try reflexivity; lia. }
  rewrite E. apply (er_formula_denote_subst M A rho (hra_three M a b c)).
  intros [|[|i]]; exact Ha || exact Hb || exact Hc.
Qed.

Theorem hra_order_template_denote a b :
  er_formula_denote M (hrn_pair M a b) h_order_template <-> hra_le M a b.
Proof.
  unfold h_order_template, hra_le. rewrite (er_or_denote M classic),
    (er_le_values M A (hrn_pair M a b) (Var 0) (Var 1) a b
      (er_var_eval M A _ 0) (er_var_eval M A _ 1)),
    (er_eq_values M A (hrn_pair M a b) (Var 0) (Var 1) a b
      (er_var_eval M A _ 0) (er_var_eval M A _ 1)). reflexivity.
Qed.

Theorem hra_cover_domain margin o a : hrc_value M o a ->
  (hfm_margin (hrc_structure M) margin o <-> hra_domain M margin a).
Proof.
  intro Ho. unfold hfm_margin.
  rewrite <- (hss_nat_minus_template_denote (hrc_structure M) classic margin (fun _ => o)).
  exact (hra_cover_single M HM (h_nat_minus_template margin) o a
    (h_nat_minus_template_language margin) (h_nat_minus_template_scoped margin) Ho).
Qed.

Theorem hra_domain_downward margin a b : hra_domain M margin b -> hra_le M a b -> hra_domain M margin a.
Proof.
  intros Hb Hab. pose proof (er_eq_refl M A a) as Ha. pose proof (er_eq_refl M A b) as Hbb.
  apply (proj1 (hra_cover_domain margin (hrc_const M a) a Ha)).
  exact (hfm_margin_downward (hrc_structure M) classic (hrc_model M classic HM) margin
    (hrc_const M a) (hrc_const M b)
    (proj2 (hra_cover_domain margin (hrc_const M b) b Hbb) Hb)
    (proj2 (hra_cover_le M HM (hrc_const M a) (hrc_const M b) a b Ha Hbb) Hab)).
Qed.

Theorem hra_interpretation_denote margin p : formula_wf TPred p = true -> forall rho,
  (er_formula_denote M rho (full_nat_translation margin p) <->
    sum_rel_denote (hra_structure M) (hra_domain M margin) rho p).
Proof.
  induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp]; intros Hw rho.
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Ht Hu].
    destruct (predicate_term_is_variable t Ht) as [i ->], (predicate_term_is_variable u Hu) as [j ->].
    exact (er_eq_values M A rho (Var i) (Var j) (rho i) (rho j)
      (er_var_eval M A rho i) (er_var_eval M A rho j)).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [_ Ht].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    exact (hra_instantiate1_denote h_zero_template rho (Var i) (rho i) eq_refl (er_var_eval M A rho i)).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw. destruct Hw as [[_ Ht] Hu].
    destruct (predicate_term_is_variable t Ht) as [i ->], (predicate_term_is_variable u Hu) as [j ->].
    destruct r as [|[|r]].
    + eapply iff_trans; [exact (hra_instantiate2_denote h_order_template rho (Var i) (Var j)
        (rho i) (rho j) eq_refl (er_var_eval M A rho i) (er_var_eval M A rho j))|].
      exact (hra_order_template_denote (rho i) (rho j)).
    + exact (hra_instantiate2_denote h_succ_template rho (Var i) (Var j)
        (rho i) (rho j) eq_refl (er_var_eval M A rho i) (er_var_eval M A rho j)).
    + exact (hra_instantiate2_denote h_full_nat_exp_template rho (Var i) (Var j)
        (rho i) (rho j) h_full_nat_exp_template_scoped (er_var_eval M A rho i) (er_var_eval M A rho j)).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw. destruct Hw as [[[_ Ht] Hu] Hv].
    destruct (predicate_term_is_variable t Ht) as [i ->], (predicate_term_is_variable u Hu) as [j ->],
      (predicate_term_is_variable v Hv) as [k ->].
    destruct r.
    + exact (hra_instantiate3_denote h_full_nat_add_template rho (Var i) (Var j) (Var k)
        (rho i) (rho j) (rho k) h_full_nat_add_template_scoped
        (er_var_eval M A rho i) (er_var_eval M A rho j) (er_var_eval M A rho k)).
    + exact (hra_instantiate3_denote h_full_nat_mul_template rho (Var i) (Var j) (Var k)
        (rho i) (rho j) (rho k) h_full_nat_mul_template_scoped
        (er_var_eval M A rho i) (er_var_eval M A rho j) (er_var_eval M A rho k)).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Hp Hq].
    change ((er_formula_denote M rho (full_nat_translation margin p) ->
      er_formula_denote M rho (full_nat_translation margin q)) <->
      (sum_rel_denote (hra_structure M) (hra_domain M margin) rho p ->
       sum_rel_denote (hra_structure M) (hra_domain M margin) rho q)).
    now rewrite (IHp Hp rho), (IHq Hq rho).
  - change ((~er_formula_denote M rho (full_nat_translation margin p)) <->
      ~sum_rel_denote (hra_structure M) (hra_domain M margin) rho p).
    now rewrite (IHp Hw rho).
  - change ((forall x, er_formula_denote M (er_extend M x rho) (h_nat_minus_template margin) ->
      er_formula_denote M (er_extend M x rho) (full_nat_translation margin p)) <->
      forall x, hra_domain M margin x ->
      sum_rel_denote (hra_structure M) (hra_domain M margin) (er_extend M x rho) p).
    split; intros H x Hx.
    + apply (proj1 (IHp Hw (er_extend M x rho))), H.
      exact (proj2 (eas_domain_denote M A (h_nat_minus_template margin) (er_extend M x rho)
        (h_nat_minus_template_scoped margin)) Hx).
    + apply (proj2 (IHp Hw (er_extend M x rho))), H.
      exact (proj1 (eas_domain_denote M A (h_nat_minus_template margin) (er_extend M x rho)
        (h_nat_minus_template_scoped margin)) Hx).
Qed.

End PredicateSemantics.
Print Assumptions hra_instantiate2_denote.
Print Assumptions hra_instantiate3_denote.
Print Assumptions hra_order_template_denote.
Print Assumptions hra_domain_downward.
Print Assumptions hra_interpretation_denote.
