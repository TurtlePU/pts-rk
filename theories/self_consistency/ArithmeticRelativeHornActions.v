(** Exact parameter actions and literal clause instances for the auxiliary
    relation. Original and recursive tables remain distinct under binders. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticPositiveSyntax ArithmeticBoundedHornOperator ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax ArithmeticGroundHornSyntax ArithmeticRelativeHornSyntax.
Module ArithmeticRelativeHornActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticHornOperatorActions.ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.
Lemma external_rename ts k f R m (HT:Forall (fun t=>term_bound t<=k) ts) :
  rename_formula (lift_many k f) (formula_of (references ts) (up k R) (up k m))=
  formula_of (references ts) (up k (rename_term f R)) (up k (rename_term f m)).
Proof. rewrite formula_rename,ArithmeticHornOperatorActions.references_fixed by exact HT;
  rewrite !up_rename;reflexivity. Qed.
Lemma rule_rename V R m r f :
  rename (lift_rename f) (rule_operator (shift_term V) (shift_term R) (shift_term m) r)=
  rule_operator (shift_term (rename_term f V)) (shift_term (rename_term f R)) (shift_term (rename_term f m)) r.
Proof.
  unfold rule_operator;rewrite witnesses_rename,rename_shift.
  cbn [rename rename_formula rename_term].
  rewrite (local_term _ _ _ (head_bound (body r))).
  pose proof (lift_many_after (local_count (body r)) (lift_rename f) 0) as E.
  cbn [lift_rename] in E;rewrite Nat.add_0_r in E;rewrite E.
  unfold tests;rewrite tests_fixed by apply guard_bounds.
  rewrite ArithmeticHornOperatorActions.references_fixed by apply recursive_bounds.
  rewrite external_rename by apply external_bounds;rewrite !rename_shift;reflexivity.
Qed.
Lemma operator_rename P V R m f :
  rename (lift_rename f) (operator P (shift_term V) (shift_term R) (shift_term m))=
  operator P (shift_term (rename_term f V)) (shift_term (rename_term f R)) (shift_term (rename_term f m)).
Proof. induction P;cbn [operator rename rename_formula];[reflexivity|rewrite rule_rename,IHP;reflexivity]. Qed.
Definition matrix r R m T n t:=And (Eq (head (body r)) (up (local_count (body r)) t))
  (And (tests (body r))
    (And (values (predicate (up (local_count (body r)) T) (up (local_count (body r)) n)) (recursive r))
      (values (predicate (up (local_count (body r)) R) (up (local_count (body r)) m)) (external r)))).
Definition rule_at r V R m T n t:=inst t
  (formula_of (rule_operator (shift_term V) (shift_term R) (shift_term m) r) (shift_term T) (shift_term n)).
Definition program_at P V R m T n t:=inst t
  (formula_of (operator P (shift_term V) (shift_term R) (shift_term m)) (shift_term T) (shift_term n)).
Lemma rule_exact r V R m T n t : rule_at r V R m T n t=
  exists_block (local_count (body r)) V (matrix r R m T n t).
Proof.
  unfold rule_at,rule_operator,inst;rewrite witnesses_formula,block_subst,instantiate_shift_term.
  cbn [formula_of subst_formula subst_term].
  rewrite (lifted_fixed _ _ _ (head_bound (body r))).
  pose proof (lifts_after (local_count (body r)) (replace_zero t) 0) as E.
  rewrite Nat.add_0_r in E;cbn [replace_zero] in E;rewrite E.
  unfold tests;rewrite guards_fixed by apply guard_bounds.
  rewrite ArithmeticGroundHornSyntax.references_subst by apply recursive_bounds.
  rewrite ArithmeticGroundHornSyntax.references_subst by apply external_bounds.
  rewrite !lifted_up,!instantiate_shift_term,!reference_values;reflexivity.
Qed.
End ArithmeticRelativeHornActions.
Print Assumptions ArithmeticRelativeHornActions.operator_rename.
Print Assumptions ArithmeticRelativeHornActions.rule_exact.
