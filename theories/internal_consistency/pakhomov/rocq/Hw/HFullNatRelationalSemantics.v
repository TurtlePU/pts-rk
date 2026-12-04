(** The natural-ordinal subtype gives exactly the full-NAT predicate
    semantics, including all quantifiers. No arithmetic closure is needed. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation
  HSetSemantics HSetoidSemantics HSetoidFacts HFullNatGraphs HFullNatStructure
  HFiniteMarginSemantics HSmallDomain EARelationalSemantics SumRelationalSemantics.
Unset Implicit Arguments.
Local Opaque hfg_add hfg_mul hfg_exp h_full_nat_add_template
  h_full_nat_mul_template h_full_nat_exp_template hs_formula_denote.

Theorem hfs_relational_denote M (classic : h_classical) anchor Hanchor p :
  formula_wf TPred p = true ->
  forall (rho : er_valuation (hfs_natural_structure M anchor Hanchor)) tau,
  (forall i, proj1_sig (rho i) = tau i) ->
  (sum_rel_denote (hfs_natural_structure M anchor Hanchor) (fun _ => True) rho p <->
    hfm_denote M (hsd_interpretation 0) (hss_nat M) tau p).
Proof.
  induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    intros Hw rho tau E.
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Ht Hu].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct (predicate_term_is_variable u Hu) as [j ->].
    change (hs_equality M (proj1_sig (rho i)) (proj1_sig (rho j)) <->
      hs_equality M (tau i) (tau j)). now rewrite (E i), (E j).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [_ Ht].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    change (hss_empty M (proj1_sig (rho i)) <-> hs_formula_denote M tau (empty (Var i))).
    rewrite hss_empty_denote. cbn [hs_term_denote]. now rewrite E.
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[_ Ht] Hu].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct (predicate_term_is_variable u Hu) as [j ->].
    destruct r as [|[|r]].
    + change ((hs_membership M (proj1_sig (rho i)) (proj1_sig (rho j)) \/
        hs_equality M (proj1_sig (rho i)) (proj1_sig (rho j))) <->
        hs_formula_denote M tau (Or (mem (Var i) (Var j)) (Eq (Var i) (Var j)))).
      rewrite (hss_denote_or M classic).
      change ((hs_membership M (proj1_sig (rho i)) (proj1_sig (rho j)) \/
        hs_equality M (proj1_sig (rho i)) (proj1_sig (rho j))) <->
        hs_membership M (tau i) (tau j) \/ hs_equality M (tau i) (tau j)).
      now rewrite (E i), (E j).
    + change (hss_successor M (proj1_sig (rho i)) (proj1_sig (rho j)) <->
        hs_formula_denote M tau (successor (Var i) (Var j))).
      rewrite (hss_successor_denote M classic). cbn [hs_term_denote]. now rewrite (E i), (E j).
    + change (hfg_exp M (proj1_sig (rho i)) (proj1_sig (rho j)) <->
        hs_formula_denote M tau (instantiate2 h_full_nat_exp_template (Var i) (Var j))).
      rewrite (hsd_instantiate2_denote M tau _ _ _ h_full_nat_exp_template_scoped).
      change (hfg_exp M (proj1_sig (rho i)) (proj1_sig (rho j)) <-> hfg_exp M (tau i) (tau j)).
      now rewrite (E i), (E j).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[[_ Ht] Hu] Hv].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct (predicate_term_is_variable u Hu) as [j ->].
    destruct (predicate_term_is_variable v Hv) as [k ->].
    destruct r.
    + change (hfg_add M (proj1_sig (rho i)) (proj1_sig (rho j)) (proj1_sig (rho k)) <->
        hs_formula_denote M tau (instantiate3 h_full_nat_add_template (Var i) (Var j) (Var k))).
      rewrite (hsd_instantiate3_denote M tau _ _ _ _ h_full_nat_add_template_scoped).
      change (hfg_add M (proj1_sig (rho i)) (proj1_sig (rho j)) (proj1_sig (rho k)) <->
        hfg_add M (tau i) (tau j) (tau k)). now rewrite (E i), (E j), (E k).
    + change (hfg_mul M (proj1_sig (rho i)) (proj1_sig (rho j)) (proj1_sig (rho k)) <->
        hs_formula_denote M tau (instantiate3 h_full_nat_mul_template (Var i) (Var j) (Var k))).
      rewrite (hsd_instantiate3_denote M tau _ _ _ _ h_full_nat_mul_template_scoped).
      change (hfg_mul M (proj1_sig (rho i)) (proj1_sig (rho j)) (proj1_sig (rho k)) <->
        hfg_mul M (tau i) (tau j) (tau k)). now rewrite (E i), (E j), (E k).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Hp Hq].
    cbn [sum_rel_denote hfm_denote]. now rewrite (IHp Hp rho tau E), (IHq Hq rho tau E).
  - cbn [formula_wf] in Hw. cbn [sum_rel_denote hfm_denote]. now rewrite (IHp Hw rho tau E).
  - cbn [formula_wf] in Hw. cbn [sum_rel_denote hfm_denote]. split.
    + intros Hall x Hx.
      apply (proj1 (IHp Hw (er_extend (hfs_natural_structure M anchor Hanchor) (exist _ x Hx) rho) (hs_extend M x tau)
        ltac:(intros [|i]; cbn [er_extend hs_extend proj1_sig]; [reflexivity|apply E]))).
      exact (Hall (exist _ x Hx) I).
    + intros Hall [x Hx] _.
      apply (proj2 (IHp Hw (er_extend (hfs_natural_structure M anchor Hanchor) (exist _ x Hx) rho) (hs_extend M x tau)
        ltac:(intros [|i]; cbn [er_extend hs_extend proj1_sig]; [reflexivity|apply E]))).
      exact (Hall x Hx).
Qed.

Theorem hfs_project_denote M (classic : h_classical) anchor Hanchor p :
  formula_wf TPred p = true ->
  forall rho : er_valuation (hfs_natural_structure M anchor Hanchor),
  (sum_rel_denote (hfs_natural_structure M anchor Hanchor) (fun _ => True) rho p <->
    hfm_denote M (hsd_interpretation 0) (hss_nat M) (hfs_project M anchor Hanchor rho) p).
Proof. intros Hw rho. apply hfs_relational_denote; [exact classic|exact Hw|reflexivity]. Qed.

Print Assumptions hfs_relational_denote.
Print Assumptions hfs_project_denote.
