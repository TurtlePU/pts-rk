(** Concrete parameter environments for the bounded H interpretation.  In the
    separation instance the separated element occupies slot zero, followed by
    the five tower parameters and then the original H environment. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EAAckermannModelCarrier
  EAAckermannInterpretationSyntax EAAckermannInterpretation.
Unset Implicit Arguments.

Definition eai_parameters (i : nat) := Var (5 + i).

Definition eai_valuation M c w n B D (tau : nat -> eah_carrier M D) : er_valuation M :=
  fun i => match i with
  | 0 => c | 1 => w | 2 => n | 3 => B | 4 => D
  | S (S (S (S (S j)))) => eah_value M D (tau j)
  end.

Definition eai_template p :=
  eai_formula (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) eai_parameters p.

Definition eai_separation_template p :=
  eai_formula (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (up_subst eai_parameters) p.

Theorem eai_template_delta0 p : delta0b TEA (eai_template p) = true.
Proof. apply eai_formula_delta0; reflexivity. Qed.

Theorem eai_separation_template_delta0 p :
  delta0b TEA (eai_separation_template p) = true.
Proof. apply eai_formula_delta0; try reflexivity. intros [|i]; reflexivity. Qed.

Theorem eai_template_scoped p k : scoped k p = true ->
  scoped (5 + k) (eai_template p) = true.
Proof.
  intro Hp. apply (eai_formula_scoped p k); try exact Hp;
    try (cbn [scoped_term]; apply Nat.ltb_lt; lia).
  intros i Hi. cbn [scoped_term eai_parameters]. apply Nat.ltb_lt. lia.
Qed.

Theorem eai_separation_template_scoped p k : scoped (S k) p = true ->
  scoped (6 + k) (eai_separation_template p) = true.
Proof.
  intro Hp. apply (eai_formula_scoped p (S k)); try exact Hp;
    try (cbn [scoped_term]; apply Nat.ltb_lt; lia).
  intros [|i] Hi; cbn [up_subst eai_parameters ren_term scoped_term];
    apply Nat.ltb_lt; lia.
Qed.

Section Templates.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M) (c w n B D : er_carrier M) (z : eah_carrier M D).
Let A := er_model_algebra M HM.
Let H := eah_structure M c w n B D z.

Lemma eai_parameter_evaluations tau i :
  er_term_denote M (eai_valuation M c w n B D tau)
    (eai_parameters i) (eah_value M D (tau i)).
Proof. exact (er_var_eval M A (eai_valuation M c w n B D tau) (5 + i)). Qed.

Theorem eai_template_denote p tau : formula_wf TH p = true ->
  (er_formula_denote M (eai_valuation M c w n B D tau) (eai_template p) <->
    er_formula_denote H tau p).
Proof.
  intro Hp. apply (eai_formula_denote M classic HM c w n B D z p Hp);
    try apply eai_parameter_evaluations; apply er_var_eval, A.
Qed.

Theorem eai_separation_template_denote p tau (x : eah_carrier M D) :
  formula_wf TH p = true ->
  (er_formula_denote M
    (er_extend M (eah_value M D x) (eai_valuation M c w n B D tau))
    (eai_separation_template p) <->
    er_formula_denote H (er_extend H x tau) p).
Proof.
  intro Hp. apply (eai_formula_denote M classic HM c w n B D z p Hp);
    try (apply er_var_eval, A).
  intros [|i]; cbn [up_subst eai_parameters ren_term]; apply er_var_eval, A.
Qed.

End Templates.

Print Assumptions eai_template_delta0.
Print Assumptions eai_separation_template_delta0.
Print Assumptions eai_template_scoped.
Print Assumptions eai_separation_template_scoped.
Print Assumptions eai_template_denote.
Print Assumptions eai_separation_template_denote.
