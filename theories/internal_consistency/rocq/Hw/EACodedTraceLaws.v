(** The three semantic coding facts used by the forward translation.
    Every field concerns the unchanged concrete EA formula in an arbitrary
    model of the original EA axioms. A supplier proves this record with the
    explicit classical-logic parameter used throughout the model argument;
    the record does not postulate a new induction or coding principle. *)
From Hw Require Import Syntax Theories SuperexponentialCut EARelationalSemantics.
Unset Implicit Arguments.

Record eac_coded_trace_laws : Prop := {
  eac_zero_valid : forall M : ea_rel_structure, er_model M ->
    forall rho : er_valuation M,
    er_formula_denote M rho (bounded_tower_formula zero zero);
  eac_step_valid : forall M : ea_rel_structure, er_model M ->
    forall rho : er_valuation M,
    er_formula_denote M rho
      (Imp (bounded_tower_formula (Var 0) (Var 1))
        (bounded_tower_formula (succ (Var 0)) (exp2 (Var 1))));
  eac_downward_valid : forall M : ea_rel_structure, er_model M ->
    forall rho : er_valuation M,
    er_formula_denote M rho
      (Imp (superexp_cut_formula (Var 0))
        (Imp (le (Var 1) (Var 0)) (superexp_cut_formula (Var 1))))
}.
