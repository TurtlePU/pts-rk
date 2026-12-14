(** Interval subtraction and adjacent halves are direct consequences of
    the original EA bounded-induction scheme. *)
From Hw Require Import Syntax Theories TraceFormulas EARelationalSemantics
  EARelationalModelLaws EASumAdditionLaws SumArithmeticLaws EANativeDivision.
Unset Implicit Arguments.

Definition eas_difference_template :=
  Imp (le (Var 1) (Var 0))
    (Ex (And (le (Var 0) (Var 1)) (Eq (add (Var 2) (Var 0)) (Var 1)))).
Definition eas_halves_template :=
  Ex (And (le (Var 0) (Var 1)) (half_graph_formula (Var 1) (Var 0))).

Theorem eas_add_interval M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a c : er_order M a c -> exists b, er_addition M a b c.
Proof. exact (ean_add_interval M classic HM a c). Qed.

Theorem ea_sum_add_laws M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) (B : er_base_laws M) : sum_add_laws M.
Proof.
  apply (ea_sum_add_laws_from_interval M classic HM B).
  exact (eas_add_interval M classic HM).
Qed.

Theorem ea_sum_halving_law M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) (B : er_base_laws M) : sum_halving_law M.
Proof. exact (ean_halving M classic HM). Qed.

Print Assumptions eas_add_interval.
Print Assumptions ea_sum_add_laws.
Print Assumptions ea_sum_halving_law.
