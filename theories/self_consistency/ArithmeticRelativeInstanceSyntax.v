(** Parameter actions and identity local assignments for relative Horn
    instances. These identities support carrier enlargement without changing
    a clause, its witnesses, guards or original external premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality ArithmeticFormulaActions
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseInvariant ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticHornInstanceSyntax ArithmeticLocalAssignments
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.
Module ArithmeticRelativeInstanceSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions.
Lemma at_rename r V R m T n t f : rename_formula f (rule_at r V R m T n t)=
  rule_at r (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f n) (rename_term f t).
Proof. unfold rule_at;rewrite renamed_instance,formula_rename,rule_rename,!rename_shift;reflexivity. Qed.
Lemma program_at_rename P V R m T n t f : rename_formula f (program_at P V R m T n t)=
  program_at P (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f n) (rename_term f t).
Proof. unfold program_at;rewrite renamed_instance,formula_rename,operator_rename,!rename_shift;reflexivity. Qed.
Lemma rule_self r V R m T n : rule_at r V R m T n (Var 0)=formula_of (rule_operator V R m r) T n.
Proof.
  rewrite rule_exact;unfold rule_operator;rewrite witnesses_formula;cbn [formula_of];rewrite !reference_values.
  unfold matrix,up;cbn [rename_term];rewrite Nat.add_0_r;reflexivity.
Qed.
Lemma program_self P V R m T n : program_at P V R m T n (Var 0)=formula_of (operator P V R m) T n.
Proof. induction P;[reflexivity|change (Or (rule_at a V R m T n (Var 0)) (program_at P V R m T n (Var 0))=
  Or (formula_of (rule_operator V R m a) T n) (formula_of (operator P V R m) T n));rewrite rule_self,IHP;reflexivity]. Qed.
Lemma assigned_fixed t k : term_bound t<=k->subst_term (assign k Var) t=t.
Proof. apply term_fixed. Qed.
Lemma assigned_list_fixed ts k : Forall (fun t=>term_bound t<=k) ts->
  map (subst_term (assign k Var)) ts=ts.
Proof. intro H;induction H;cbn [map];[reflexivity|rewrite assigned_fixed,IHForall by assumption;reflexivity]. Qed.
Lemma assigned_tests_fixed r : subst_formula (assign (local_count (body r)) Var) (tests (body r))=tests (body r).
Proof. unfold tests;apply guard_fixed,guard_bounds. Qed.
End ArithmeticRelativeInstanceSyntax.
Print Assumptions ArithmeticRelativeInstanceSyntax.rule_self.
Print Assumptions ArithmeticRelativeInstanceSyntax.assigned_tests_fixed.
