(** Original H proofs of the two zero clauses, using the outermost published
    graph lift. The recursive disjunct requires a predecessor of the empty set. *)
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HInterpretation HOrdinalGraphs
  HNativeFullNatSyntax HFullNatGraphLaws HFullNatGraphs.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardOrdinals
  RelativeCardProof RelativeCardPairs RelativeCardAddition GraphRecursions.
Unset Implicit Arguments.

Section Relative.
Variable B : Prop.
Variable M : h_setoid_structure.
Variable hm : RelativeRecovery.laws B M.
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation empty_set := (RelativeCardOrdinals.empty_set B M).

Lemma impossible a z (ez : empty_set z) (s : RelativeCardOrdinals.successor B M a z) : B.
Proof. exact (ez a (RelativeCardOrdinals.self_in_successor B M hm a z s)). Qed.

Lemma mul_zero v : reads v hfg_mul_zero_statement.
Proof.
  intros na ez. apply RelativeCardPairs.iff_read.
  rewrite GraphRecursions.mul_read. unfold GraphRecursions.graph.
  rewrite hns_mul_exact_syntax. set (u := hs_extend M (v 0) (hs_extend M (v 1) (fun _ => v 2))).
  change (reads u (hns_mul_lift_template (hns_mul_stage_template 4)) <-> empty_set (v 2)).
  unfold hns_mul_lift_template. rewrite !RelativeHLogic.conjunction, !RelativeCardAddition.nat_term,
    RelativeHLogic.alternative.
  split.
  - intros [_ [_ [_ cases]]] x mem. apply cases. intros [base|step].
    + apply RelativeHLogic.conjunction in base as [zero _]. exact (zero x mem).
    + apply RelativeHLogic.conjunction in step as [_ steps].
      apply RelativeHLogic.existential in steps. apply steps. intros [a inside].
      apply RelativeHLogic.existential in inside. apply inside. intros [b row].
      apply RelativeHLogic.conjunction in row as [next _]. apply RelativeCardOrdinals.succ_read in next.
      exact (impossible a (v 1) ez next).
  - intro zero. split;[apply (proj1 (RelativeCardAddition.nat_term B M v (Var 0))),na|].
    split;[apply RelativeCardOrdinals.empty_nat;assumption|].
    split;[apply RelativeCardOrdinals.empty_nat;assumption|].
    apply RelativeR.unit. left. apply RelativeHLogic.conjunction. split;[exact zero|].
    apply RelativeHLogic.alternative,RelativeR.unit. now right.
Qed.

Lemma exp_zero v : reads v hfg_exp_zero_statement.
Proof.
  intro ez. apply RelativeCardPairs.iff_read. rewrite (GraphRecursions.exp_read B M v _ _ (v 0)).
  unfold GraphRecursions.graph. rewrite hns_exp_exact_syntax.
  set (u := hs_extend M (v 0) (fun _ => v 1)).
  change (reads u (hns_exp_lift_template (hns_exp_stage_template 4)) <-> reads v (h_full_nat_one_formula (Var 1))).
  unfold hns_exp_lift_template. rewrite !RelativeHLogic.conjunction,!RelativeCardAddition.nat_term,
    RelativeHLogic.alternative, GraphRecursions.one_read.
  split.
  - intros [_ [_ cases]] reject. apply cases. intros [base|steps].
    + apply RelativeHLogic.conjunction in base as [_ one]. apply GraphRecursions.one_read in one. exact (one reject).
    + apply RelativeHLogic.existential in steps. apply steps. intros [a inside].
      apply RelativeHLogic.existential in inside. apply inside. intros [b row].
      apply RelativeHLogic.conjunction in row as [next _]. apply RelativeCardOrdinals.succ_read in next.
      exact (impossible a (v 0) ez next).
  - intro one. split;[apply RelativeCardOrdinals.empty_nat;assumption|]. split.
    + apply (proj1 (RelativeDomain.nat_read B M (fun _ => v 1))),RelativeHLogic.stable.
      intros reject. apply one. intros [z [zero next]]. apply reject.
      apply (proj2 (RelativeDomain.nat_read B M (fun _ => v 1))).
      apply (RelativeCardOrdinals.succ_nat B M hm z (v 1));[apply RelativeCardOrdinals.empty_nat;assumption|exact next].
    + apply RelativeR.unit. left. apply RelativeHLogic.conjunction. split;[exact ez|].
      apply GraphRecursions.one_read. exact one.
Qed.
End Relative.

Theorem hilbert_mul_zero : Provable TH hfg_mul_zero_statement.
Proof. apply (RelativeCardProof.complete_open 3); [reflexivity|reflexivity|exact mul_zero]. Qed.
Theorem hilbert_exp_zero : Provable TH hfg_exp_zero_statement.
Proof. apply (RelativeCardProof.complete_open 2); [reflexivity|reflexivity|exact exp_zero]. Qed.
Print Assumptions hilbert_mul_zero.
Print Assumptions hilbert_exp_zero.
