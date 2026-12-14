(** Predicate interpretation of original Horn clauses, retaining local bounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticDomainSyntax ArithmeticFormulaSubstitution ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseInvariant
  ArithmeticClauseAssignments ArithmeticPositiveSyntax ArithmeticBoundedHornOperator ArithmeticPositiveInterpretation.
Module ArithmeticHornPredicateSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticDomainSyntax.ArithmeticDomainSyntax
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
  ArithmeticPositiveInterpretation.ArithmeticPositiveInterpretation.
Lemma parameters_zero I : parameters 0 I=I.
Proof. unfold parameters;rewrite <- (subst_formula_identity I) at 2;rewrite <-variables_substitution;
  apply subst_formula_ext;intros [|i];reflexivity. Qed.
Lemma parameters_next k I : parameters k (insert I)=parameters (S k) I.
Proof. unfold parameters,insert;rewrite rename_formula_comp;apply rename_formula_ext;
  intros [|i];cbn [lift_rename];[reflexivity|f_equal;apply Nat.add_succ_r]. Qed.
Lemma witness_interpret k : forall V p I n,interpret (witnesses k V p) I n=
  exists_block k V (interpret p (parameters k I) (up k n)).
Proof. induction k;intros;cbn [witnesses interpret exists_block].
  - rewrite parameters_zero;unfold up;rewrite term_identity;reflexivity.
  - rewrite IHk,parameters_next,up_next;reflexivity.
Qed.
Definition fresh_unbounded k : forall V G A,derives G (ArithmeticQuantifierBlocks.alls k A)->
  derives (context k V G) A.
Proof. induction k;intros V G A H;cbn [context ArithmeticQuantifierBlocks.alls] in *;[exact H|].
  apply IHk,under;exact (fresh_all G _ H). Defined.
Definition reference_properties ts : forall G I n,derives G (interpret (references ts) I n)->
  derives G (values I ts).
Proof. induction ts;intros G I n H;[apply eq_reflexivity|].
  apply and_intro;[eapply and_right;eapply and_left;exact H|eapply IHts;eapply and_right;exact H]. Defined.
End ArithmeticHornPredicateSyntax.
Print Assumptions ArithmeticHornPredicateSyntax.reference_properties.
