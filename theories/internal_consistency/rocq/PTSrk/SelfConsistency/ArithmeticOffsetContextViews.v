(** Local views retain the literal insertion-clause witnesses and fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticBoundedHornOperator ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticContextInsertionBounds.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticOffsetContextData ArithmeticOffsetContextParameters.
Module ArithmeticOffsetContextViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticHornOperatorActions.ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticContextInsertionBounds.ArithmeticContextInsertionBounds.
Import ArithmeticOffsetContextData.ArithmeticOffsetContextData ArithmeticOffsetContextParameters.ArithmeticOffsetContextParameters.
Definition base_arguments:=[Var 0;Var 1;Zero;Var 2].
Definition lift_arguments:=[Succ (Var 0);binary GExtend (Var 1) (Var 4);Succ (Var 2);binary GExtend (Var 3) (Var 5)].
Definition base_argument G P i D k E j
  (H:derives G (base_point (up_parameters 3 P) (up 3 (query i D k E)) (Var 0) (Var 1) (Var 2))) :
  derives G (Eq (nth j base_arguments Zero) (up 3 (nth j [i;D;k;E] Zero))).
Proof.
  pose proof (and_left _ _ _ H) as HE.
  change (derives G (Eq (invoke Context base_arguments) (up 3 (invoke Context [i;D;k;E])))) in HE.
  unfold up in HE;rewrite ArithmeticCallSyntax.invoke_rename in HE.
  pose proof (ArithmeticCallArguments.argument G Context Context base_arguments _ j HE) as HH.
  rewrite ArithmeticArgumentPruning.nth_rename in HH;exact HH.
Defined.
Definition lift_argument G P I r i D k E j
  (H:derives G (lift_point (up_parameters 6 P) (up 6 I) (up 6 r) (up 6 (query i D k E))
    (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5))) :
  derives G (Eq (nth j lift_arguments Zero) (up 6 (nth j [i;D;k;E] Zero))).
Proof.
  pose proof (and_left _ _ _ H) as HE.
  change (derives G (Eq (invoke Context lift_arguments) (up 6 (invoke Context [i;D;k;E])))) in HE.
  unfold up in HE;rewrite ArithmeticCallSyntax.invoke_rename in HE.
  pose proof (ArithmeticCallArguments.argument G Context Context lift_arguments _ j HE) as HH.
  rewrite ArithmeticArgumentPruning.nth_rename in HH;exact HH.
Defined.
End ArithmeticOffsetContextViews.
Print Assumptions ArithmeticOffsetContextViews.base_argument.
Print Assumptions ArithmeticOffsetContextViews.lift_argument.
