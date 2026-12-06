(** The zero equation uses only the outermost lift of the published addition
    graph. A successor witness in its second disjunct contradicts emptiness. *)
From Hw Require Import Theories Syntax Hilbert HInterpretation HOrdinalGraphs HSetoidSemantics
 HNativeFullNatSyntax HFullNatGraphLaws HFullNatGraphs FullNATInterpretation.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardProof RelativeCardOrdinals ForwardPositive ForwardSwap.
From CutTransfer Require Transfer.
Unset Implicit Arguments.
Section Model.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation r := (RelativeRecovery.interpret B M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Lemma nat_term v a : r v (hns_nat a) <-> RelativeDomain.natural B M (hs_term_denote M v a).
Proof.
  unfold hns_nat. rewrite (RelativeHLogic.at_slot B M h_nat_template h_nat_template_scoped).
  apply RelativeDomain.nat_read.
Qed.
Lemma zero_at_lift p v :
  RelativeDomain.natural B M (v 0) -> RelativeCardOrdinals.empty_set B M (v 1) ->
  (r v (hns_add_lift_template p) <-> E (v 2) (v 0)).
Proof.
  intros na ez. unfold hns_add_lift_template.
  rewrite !RelativeHLogic.conjunction,!nat_term,RelativeHLogic.alternative.
  split.
  - intros [_ [_ [_ cases]]] reject. apply cases. intros [base|step].
    + apply RelativeHLogic.conjunction in base as [_ eq]. exact (eq reject).
    + apply RelativeHLogic.existential in step. apply step. intros [n rest].
      apply RelativeHLogic.existential in rest. apply rest. intros [q fields].
      apply RelativeHLogic.conjunction in fields as [s _]. apply RelativeCardOrdinals.succ_read in s.
      exact (ez n (RelativeCardOrdinals.self_in_successor B M hm n (v 1) s)).
  - intro eq. split;[exact na|]. split;[apply RelativeCardOrdinals.empty_nat;assumption|]. split.
    + apply (proj1 (RelativeDomain.nat_read B M (fun _=>v 2))).
      apply (proj2 (RelativeDomain.proper B M hm h_nat_template (fun _=>v 2)(fun _=>v 0)(fun _=>eq))).
      apply (proj2 (RelativeDomain.nat_read B M (fun _=>v 0))),na.
    + apply RelativeR.unit. left. apply RelativeHLogic.conjunction. split;assumption.
Qed.
Lemma zero_reads v : r v hfg_add_zero_statement.
Proof.
  intros na ez. apply RelativeHLogic.conjunction.
  change ((r v (h_full_nat_add_formula (Var 0)(Var 1)(Var 2)) -> E (v 2) (v 0)) /\
          (E (v 2) (v 0) -> r v (h_full_nat_add_formula (Var 0)(Var 1)(Var 2)))).
  unfold h_full_nat_add_formula,h_instance. rewrite RelativeHLogic.substitution,hns_add_exact_syntax.
  apply (zero_at_lift (hns_add_stage_template 4)
    (fun i => hs_term_denote M v (h_slots (cons (Var 0) (cons (Var 1) (cons (Var 2) nil))) i)));[apply (proj1 (nat_term v (Var 0))),na|exact ez].
Qed.
End Model.

Theorem hilbert_zero : Provable TH hfg_add_zero_statement.
Proof. apply (RelativeCardProof.complete_open 3);[reflexivity|reflexivity|exact zero_reads]. Qed.

Theorem commute (step : Provable TH hfg_add_successor_statement) m :
  Provable TH (full_nat_translation m ForwardSwap.sentence).
Proof. exact (ForwardPositive.hilbert RelativeCardProof.hilbert_regularity hilbert_zero step m). Qed.
Definition stage (step : Provable TH hfg_add_successor_statement) m :
  {b : nat & {t : Transfer.closed_at (Transfer.classifier ForwardSwap.sentence m b) | 0<b}} :=
  ForwardPositive.at_positive_stage RelativeCardProof.hilbert_regularity hilbert_zero step m.
Print Assumptions hilbert_zero.
Print Assumptions stage.
