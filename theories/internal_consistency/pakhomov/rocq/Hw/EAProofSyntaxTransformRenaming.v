(** Literal numeric graphs for ren S and ren (up_ren S), including arbitrary
    open variables.  Binder depth is adjusted at each All constructor. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith.
From Hw Require Import Syntax Theories ArithmeticSemantics
  EAProofSyntaxTransformConstructors EAProofSyntaxTransformTermInstances
  EAProofSyntaxTransformFormula EAProofSyntaxTransformFormulaCorrect EAProofSyntaxTransformFormulaGuards.
Set Implicit Arguments.
Open Scope N_scope.

Definition eapt_ren_formula cutoff source output :=
  eapt_formula_graph eapt_rename_variable zero cutoff source output.

Lemma eapt_map_rename p d :
  eapt_map (fun k i => Var (eapt_ren_map k i)) d p = ren (eapt_ren_map d) p.
Proof.
  revert d. induction p; intro d; cbn [eapt_map ren]; rewrite <- ?ren_term_as_subst;
    rewrite ?IHp, ?IHp1, ?IHp2; try reflexivity.
  f_equal. apply ren_ext, eapt_ren_map_successor.
Qed.

Theorem eapt_ren_formula_correct rho cutoff source output :
  formula_denote rho (eapt_ren_formula cutoff source output) <-> exists p,
    formula_wf TH p = true /\ term_denote rho source = eapt_formcode p /\
    term_denote rho output = eapt_formcode (ren (eapt_ren_map (term_denote rho cutoff)) p).
Proof.
  unfold eapt_ren_formula. rewrite (@eapt_formula_graph_correct rho eapt_rename_variable zero cutoff source output
    (fun k i => Var (eapt_ren_map k i)) eapt_rename_variable_bounded
    (eapt_rename_variable_correct 0)).
  now setoid_rewrite eapt_map_rename.
Qed.

Theorem eapt_ren_formula_shift rho source output :
  formula_denote rho (eapt_ren_formula zero source output) <-> exists p,
    formula_wf TH p = true /\ term_denote rho source = eapt_formcode p /\
    term_denote rho output = eapt_formcode (ren S p).
Proof.
  rewrite eapt_ren_formula_correct. cbn [term_denote zero].
  assert (E : forall p, ren (eapt_ren_map 0) p = ren S p).
  { intro p. apply ren_ext, eapt_ren_map_zero. }
  now setoid_rewrite E.
Qed.

Theorem eapt_ren_formula_under_shift rho source output :
  formula_denote rho (eapt_ren_formula one source output) <-> exists p,
    formula_wf TH p = true /\ term_denote rho source = eapt_formcode p /\
    term_denote rho output = eapt_formcode (ren (up_ren S) p).
Proof.
  rewrite eapt_ren_formula_correct. cbn [term_denote one zero succ arithmetic_fn1].
  assert (E : forall p, ren (eapt_ren_map 1) p = ren (up_ren S) p).
  { intro p. apply ren_ext. intro i. change (eapt_ren_map (N.succ 0) i = up_ren S i).
    rewrite eapt_ren_map_successor.
    destruct i; cbn [up_ren]; [reflexivity|now rewrite eapt_ren_map_zero]. }
  now setoid_rewrite E.
Qed.

Theorem eapt_ren_formula_delta0 cutoff source output : term_wf TEA cutoff = true ->
  term_wf TEA source = true -> term_wf TEA output = true ->
  delta0b TEA (eapt_ren_formula cutoff source output) = true.
Proof. intros. apply eapt_formula_graph_delta0; assumption || reflexivity. Qed.

Example eapt_ren_formula_template_scoped : scoped 3 (eapt_ren_formula (Var 0) (Var 1) (Var 2)) = true.
Proof. reflexivity. Qed.

Print Assumptions eapt_ren_formula_correct.
Print Assumptions eapt_ren_formula_shift.
Print Assumptions eapt_ren_formula_under_shift.
Print Assumptions eapt_ren_formula_delta0.
