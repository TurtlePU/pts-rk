(** Exact formula actions for the original bounded positive Horn operator. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality ArithmeticFormulaSubstitution
  ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticTraceSyntax
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution ArithmeticClauseAssignments
  ArithmeticPositiveSyntax ArithmeticBoundedHornOperator ArithmeticFiniteComprehension ArithmeticFiniteSetActions.
Module ArithmeticHornInstanceSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition predicate T n:=And (Le (Succ (Var 0)) (shift_term n)) (member (shift_term T) (Var 0)).
Lemma predicate_inst T n t : inst t (predicate T n)=And (Le (Succ t) n) (member T t).
Proof. unfold predicate,inst;cbn [subst_formula subst_term replace_zero];
  rewrite member_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma predicate_rename T n f : rename_formula (lift_rename f) (predicate T n)=
  predicate (rename_term f T) (rename_term f n).
Proof. unfold predicate;cbn [rename_formula rename_term lift_rename];rewrite member_rename,!rename_shift;reflexivity. Qed.
Lemma reference_values ts T n : formula_of (references ts) T n=values (predicate T n) ts.
Proof. induction ts;cbn [references formula_of values formulas map];[reflexivity|].
  rewrite predicate_inst;f_equal;exact IHts. Qed.
Lemma witnesses_formula k : forall V p T n,formula_of (witnesses k V p) T n=
  exists_block k V (formula_of p (up k T) (up k n)).
Proof. induction k;intros;cbn [witnesses formula_of exists_block].
  - unfold up;rewrite !term_identity;reflexivity.
  - rewrite IHk,!up_next;reflexivity.
Qed.
Lemma guard_fixed gs k s : Forall (fun g=>constraint_bound g<=k) gs->
  subst_formula (extend k s) (functional (conjunction (map constraint_formula gs)))=
  functional (conjunction (map constraint_formula gs)).
Proof. intro H;induction H;cbn [map conjunction functional subst_formula subst_term];[reflexivity|].
  rewrite IHForall;f_equal;destruct x;cbn [constraint_formula functional subst_formula constraint_bound] in *;
    rewrite !term_fixed by lia;reflexivity. Qed.
Lemma references_fixed ts k s T n : Forall (fun t=>term_bound t<=k) ts->
  subst_formula (extend k s) (formula_of (references ts) T n)=
  formula_of (references ts) (subst_term (extend k s) T) (subst_term (extend k s) n).
Proof. intro H;induction H;cbn [references formula_of subst_formula subst_term];[reflexivity|].
  rewrite member_subst,!(term_fixed x k s H),IHForall;reflexivity. Qed.
Lemma cons_shift h t : subst_term (cons h Var) (shift_term t)=t.
Proof. unfold shift_term;rewrite subst_rename_term;change (subst_term Var t=t);apply subst_term_identity. Qed.
Lemma clause_assignment c T n h :
  subst_formula (extend (local_count c) (cons h Var))
    (formula_of (Both (Guard (Eq (head c) (Var (local_count c))))
      (Both (Guard (tests c)) (references (premises c))))
      (up (local_count c) (shift_term T)) (up (local_count c) (shift_term n)))=
  And (Eq (head c) h) (And (tests c) (values (predicate T n) (premises c))).
Proof.
  cbn [formula_of subst_formula subst_term].
  rewrite (term_fixed _ _ _ (head_bound c)).
  replace (local_count c) with (local_count c+0) at 2 by lia.
  rewrite extend_after;cbn [cons].
  unfold tests;rewrite guard_fixed by apply guard_bounds.
  rewrite references_fixed by apply premise_bounds.
  rewrite !term_up,!cons_shift,reference_values;reflexivity.
Qed.
End ArithmeticHornInstanceSyntax.
Print Assumptions ArithmeticHornInstanceSyntax.clause_assignment.
