(** Bounded original clause certificates support the same course-of-values
    table induction. Every local and head bound is explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticRowValidity ArithmeticEarlierValidity ArithmeticTableInduction ArithmeticBoundedClauseSyntax
  ArithmeticBoundedClauseInvariant.
Module ArithmeticBoundedTableInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticRowValidity.ArithmeticRowValidity
  ArithmeticEarlierValidity.ArithmeticEarlierValidity ArithmeticTableInduction.ArithmeticTableInduction
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedClauseInvariant.ArithmeticBoundedClauseInvariant.
Definition rows P V T b n:=BAll n (Or (Eq (Var 0) (shift_term n))
  (certificates P (shift_term V) (shift_term T) (shift_term b) (Var 0))).
Definition table_induction G I P V T b n (HI:bounded I)
  (HL:derives G (program_law I V P)) (HT:derives G (rows P V T b n))
  (HV:derives G (Le T V)) : derives G (prior I T b n).
Proof.
  assert (HP:derives G (All (property I T b n))).
  { apply course_of_values;[apply property_bounded;exact HI|].
    pose proof (fresh_all G _ HT) as Hrows.
    pose proof (renaming G _ S HL) as Hlaw;rewrite laws_rename in Hlaw.
    pose proof (renaming G _ S HV) as Hbound.
    apply all_intro,imp_intro,imp_intro.
    match goal with |-derives ?C _=>
      assert (Hprior:derives C (prior (insert I) (shift_term T) (shift_term b) (Var 0)))
        by (eapply prior_from_past;[apply under,here|apply here]) end.
    eapply or_elim.
    - eapply imp_elim;[relax Hrows|].
      eapply transitive;[apply successor_right,reflexive|apply here].
    - apply false_elim;eapply imp_elim;[apply successor_impossible|].
      eapply right_equality;[apply symmetry,here|apply under,here].
    - eapply program_apply;[apply under;exact Hprior|relax Hlaw|apply here|relax Hbound]. }
  pose proof (fresh_all G _ HP) as Hvalid.
  apply all_intro,imp_intro,imp_intro;eapply imp_elim;[relax Hvalid|apply here].
Defined.
End ArithmeticBoundedTableInduction.
Print Assumptions ArithmeticBoundedTableInduction.table_induction.
