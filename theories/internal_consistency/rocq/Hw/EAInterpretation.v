(** The exact source formula phi^S and phi^(2S), in the unchanged functional
    EA signature. This is separate from the H-side interpretation and does
    not assert conservation. The source cut has a concrete bounded graph. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool NArith.NArith Lia.
From Hw Require Import Syntax Theories RelationalInterpretation ArithmeticGraphs
  ArithmeticSemantics BitAccess TraceFormulas SuperexponentialCut.
Set Implicit Arguments.
Open Scope N_scope.

Definition double_superexp_cut_formula (n : term) : formula :=
  Ex (And (half_graph_formula (ren_term S n) (Var 0))
    (superexp_cut_formula (Var 0))).
Definition double_superexp_cut_template : formula := double_superexp_cut_formula (Var 0).

Definition ea_arithmetic_interpretation (domain : formula) : relational_interpretation :=
  {| interp_domain := domain;
     interp_zero := Eq (Var 0) zero;
     interp_order := le (Var 0) (Var 1);
     interp_succ := Eq (succ (Var 0)) (Var 1);
     interp_exp := Eq (exp2 (Var 0)) (Var 1);
     interp_add := Eq (add (Var 0) (Var 1)) (Var 2);
     interp_mul := Eq (mul (Var 0) (Var 1)) (Var 2) |}.
Definition ea_superexp_translation (phi : formula) : formula :=
  translate (ea_arithmetic_interpretation superexp_cut_template) phi.
Definition ea_double_superexp_translation (phi : formula) : formula :=
  translate (ea_arithmetic_interpretation double_superexp_cut_template) phi.

Theorem double_superexp_cut_language n : term_wf TEA n = true ->
  formula_wf TEA (double_superexp_cut_formula n) = true.
Proof.
  intro H. change (formula_wf TEA (half_graph_formula (ren_term S n) (Var 0)) &&
    formula_wf TEA (superexp_cut_formula (Var 0)) = true).
  rewrite half_graph_formula_language, superexp_cut_formula_language; cbn;
    now rewrite ?term_wf_ren.
Qed.
Theorem double_superexp_cut_scoped k n : scoped_term k n = true ->
  scoped k (double_superexp_cut_formula n) = true.
Proof.
  intro H. change (scoped (S k) (half_graph_formula (ren_term S n) (Var 0)) &&
    scoped (S k) (superexp_cut_formula (Var 0)) = true).
  rewrite half_graph_formula_scoped, superexp_cut_formula_scoped; cbn;
    now rewrite ?arithmetic_scoped_lift.
Qed.
Theorem double_superexp_cut_ren rho n :
  ren rho (double_superexp_cut_formula n) = double_superexp_cut_formula (ren_term rho n).
Proof.
  unfold double_superexp_cut_formula, Ex, And; cbn [ren].
  rewrite half_graph_formula_ren, superexp_cut_formula_ren.
  cbn [ren_term up_ren]. now rewrite arithmetic_ren_lift.
Qed.
Theorem double_superexp_cut_subst sigma n :
  subst sigma (double_superexp_cut_formula n) = double_superexp_cut_formula (subst_term sigma n).
Proof.
  unfold double_superexp_cut_formula, Ex, And; cbn [subst].
  rewrite half_graph_formula_subst, superexp_cut_formula_subst.
  cbn [subst_term up_subst]. now rewrite arithmetic_subst_lift.
Qed.

Theorem ea_arithmetic_interpretation_scoped domain : scoped 1 domain = true ->
  interpretation_scopedb (ea_arithmetic_interpretation domain) = true.
Proof. intro H. unfold interpretation_scopedb, ea_arithmetic_interpretation; cbn. now rewrite H. Qed.

Theorem ea_arithmetic_translate_language domain phi :
  formula_wf TEA domain = true -> formula_wf TPred phi = true ->
  formula_wf TEA (translate (ea_arithmetic_interpretation domain) phi) = true.
Proof.
  intro Hd. induction phi as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intro H; cbn [translate formula_wf] in *.
  - apply andb_true_iff in H as [Ha Hb]. apply andb_true_iff; split; now apply predicate_term_language.
  - apply andb_true_iff in H as [_ Ha]. apply language_instantiate1;
      [reflexivity|now apply predicate_term_language].
  - apply andb_true_iff in H as [Hra Hb]. apply andb_true_iff in Hra as [_ Ha].
    destruct r as [|[|r]]; apply language_instantiate2;
      try reflexivity; now apply predicate_term_language.
  - apply andb_true_iff in H as [Hrab Hc]. apply andb_true_iff in Hrab as [Hra Hb].
    apply andb_true_iff in Hra as [_ Ha]. destruct r; apply language_instantiate3;
      try reflexivity; now apply predicate_term_language.
  - apply andb_true_iff in H as [Hp Hq]. apply andb_true_iff. split; auto.
  - now apply IHp.
  - apply andb_true_iff. split; [exact Hd|now apply IHp].
Qed.

Theorem ea_superexp_translation_language phi : formula_wf TPred phi = true ->
  formula_wf TEA (ea_superexp_translation phi) = true.
Proof. apply ea_arithmetic_translate_language. apply superexp_cut_formula_language. reflexivity. Qed.
Theorem ea_double_superexp_translation_language phi : formula_wf TPred phi = true ->
  formula_wf TEA (ea_double_superexp_translation phi) = true.
Proof. apply ea_arithmetic_translate_language. apply double_superexp_cut_language. reflexivity. Qed.
Theorem ea_superexp_translation_scoped k phi : scoped k phi = true ->
  scoped k (ea_superexp_translation phi) = true.
Proof.
  apply translate_scoped, ea_arithmetic_interpretation_scoped.
  apply superexp_cut_formula_scoped. reflexivity.
Qed.
Theorem ea_double_superexp_translation_scoped k phi : scoped k phi = true ->
  scoped k (ea_double_superexp_translation phi) = true.
Proof.
  apply translate_scoped, ea_arithmetic_interpretation_scoped.
  apply double_superexp_cut_scoped. reflexivity.
Qed.
Theorem ea_superexp_translation_subst sigma phi :
  ea_superexp_translation (subst sigma phi) = subst sigma (ea_superexp_translation phi).
Proof. apply translate_subst, ea_arithmetic_interpretation_scoped, superexp_cut_formula_scoped. reflexivity. Qed.
Theorem ea_double_superexp_translation_subst sigma phi :
  ea_double_superexp_translation (subst sigma phi) = subst sigma (ea_double_superexp_translation phi).
Proof. apply translate_subst, ea_arithmetic_interpretation_scoped, double_superexp_cut_scoped. reflexivity. Qed.

Definition ea_superexp_source_checked phi : option formula :=
  if pi1_pred_sentenceb phi then Some (ea_superexp_translation phi) else None.
Definition ea_double_superexp_source_checked phi : option formula :=
  if pi1_pred_sentenceb phi then Some (ea_double_superexp_translation phi) else None.

(** Standard predicate arithmetic, only used for standard truth/finite cases.
    The nonstandard conservation argument cannot be replaced by this model. *)
Fixpoint predicate_arithmetic_denote (rho : valuation) (p : formula) : Prop :=
  match p with
  | Eq a b => term_denote rho a = term_denote rho b
  | Rel1 _ a => term_denote rho a = 0
  | Rel2 r a b =>
      match r with
      | O => term_denote rho a <= term_denote rho b
      | S O => N.succ (term_denote rho a) = term_denote rho b
      | _ => 2 ^ term_denote rho a = term_denote rho b
      end
  | Rel3 r a b c =>
      match r with
      | O => term_denote rho a + term_denote rho b = term_denote rho c
      | _ => term_denote rho a * term_denote rho b = term_denote rho c
      end
  | Imp p q => predicate_arithmetic_denote rho p -> predicate_arithmetic_denote rho q
  | Not p => ~ predicate_arithmetic_denote rho p
  | All p => forall x, predicate_arithmetic_denote (extend_valuation x rho) p
  end.

Theorem ea_arithmetic_translate_standard domain phi :
  (forall rho, formula_denote rho domain) -> forall rho,
  formula_denote rho (translate (ea_arithmetic_interpretation domain) phi) <->
  predicate_arithmetic_denote rho phi.
Proof.
  intro Hd. induction phi as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp]; intro rho.
  - reflexivity.
  - reflexivity.
  - destruct r as [|[|r]]; reflexivity.
  - destruct r; reflexivity.
  - cbn [translate formula_denote predicate_arithmetic_denote]. now rewrite IHp, IHq.
  - cbn [translate formula_denote predicate_arithmetic_denote]. now rewrite IHp.
  - change ((forall x, formula_denote (extend_valuation x rho) domain ->
      formula_denote (extend_valuation x rho) (translate (ea_arithmetic_interpretation domain) p)) <->
      forall x, predicate_arithmetic_denote (extend_valuation x rho) p).
    split; intros H x.
    + apply (proj1 (IHp _)), H, Hd.
    + intros _. apply (proj2 (IHp _)), H.
Qed.

Theorem double_superexp_cut_standard_total rho n :
  formula_denote rho (double_superexp_cut_formula n).
Proof.
  unfold double_superexp_cut_formula, Ex. cbn [formula_denote]. intro Hnone.
  apply (Hnone (N.div2 (term_denote rho n))).
  unfold And. cbn [formula_denote]. intro H.
  apply H; [|apply superexp_cut_standard_total].
  apply half_graph_formula_denote. rewrite n_half_graph_iff.
  cbn [term_denote]. now rewrite term_denote_lift.
Qed.

Theorem ea_superexp_translation_standard phi rho :
  formula_denote rho (ea_superexp_translation phi) <-> predicate_arithmetic_denote rho phi.
Proof. apply ea_arithmetic_translate_standard. intro tau. apply superexp_cut_standard_total. Qed.
Theorem ea_double_superexp_translation_standard phi rho :
  formula_denote rho (ea_double_superexp_translation phi) <-> predicate_arithmetic_denote rho phi.
Proof. apply ea_arithmetic_translate_standard. intro tau. apply double_superexp_cut_standard_total. Qed.

Print Assumptions ea_superexp_translation_language.
Print Assumptions ea_superexp_translation_scoped.
Print Assumptions ea_superexp_translation_subst.
Print Assumptions ea_double_superexp_translation_language.
Print Assumptions ea_double_superexp_translation_scoped.
Print Assumptions ea_double_superexp_translation_subst.
Print Assumptions ea_superexp_translation_standard.
Print Assumptions ea_double_superexp_translation_standard.
