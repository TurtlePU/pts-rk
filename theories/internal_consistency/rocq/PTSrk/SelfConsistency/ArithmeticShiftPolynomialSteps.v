(** Every literal original Shift clause preserves the same square bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion
 ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticClauseArguments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCallBounds
 ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticBinaryConstructors ArithmeticPairSquaring
 ArithmeticNaturalSuccessorBound ArithmeticShiftPolynomialSyntax.
Module ArithmeticShiftPolynomialSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerInversion.ArithmeticCheckerInversion
 ArithmeticHornCases.ArithmeticHornCases ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallCongruence.ArithmeticCallCongruence
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticShiftPolynomialSyntax.ArithmeticShiftPolynomialSyntax.
Definition copy_branch G c W T t k u args
 (EH:head c=invoke Shift args) (EQ:nth 1 args Zero=nth 2 args Zero) :
 branch c G W T (Succ W) (invoke Shift [k;t;u]) (result t u).
Proof.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>pose proof (copied C c T (Succ W) Shift args [k;t;u] 1 2 EH EQ (here _ _)) as E end.
 cbn [nth] in E;unfold result;eapply left_equality;[exact E|apply ArithmeticPairSquaring.lower].
Defined.
Definition above_branch G W T t k u (HM:derives G (model W T (Succ W))) :
 branch shift_above G W T (Succ W) (invoke Shift [k;t;u]) (result t u).
Proof.
 pose proof (push 4 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 unfold branch;change (derives (matrix shift_above T (Succ W) (invoke Shift [k;t;u])::context 4 W G) (raise 4 (result t u))).
 unfold raise;rewrite result_rename;unfold result.
 match goal with |-derives ?C _=>
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 2 eq_refl (here _ _)) as EO;
 pose proof (premise C shift_above T (Succ W) (invoke Shift [k;t;u]) 0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (premise C shift_above T (Succ W) (invoke Shift [k;t;u]) 1 Natural [Var 3;Succ (Var 2)] ltac:(cbn;lia) eq_refl (here _ _)) as HB end.
 cbn [nth] in EI,EO;eapply left_equality;[exact EO|].
 eapply right_equality;[apply multiplication;exact EI|].
 eapply ArithmeticNaturalSuccessorBound.bound;[apply under;exact PM|exact HA|exact HB].
Defined.
Definition node_branch G W T q t k u (HP:derives G (before (property W T) t)) :
 branch (clause q) G W T (Succ W) (invoke Shift [k;t;u]) (result t u).
Proof.
 pose proof (push 5 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch;rewrite local_size;unfold raise;rewrite result_rename;unfold result.
 match goal with |-derives ?C _=>
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 1 (head_exact q) (here _ _)) as EI;
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 2 (head_exact q) (here _ _)) as EO;
 pose proof (first_premise C q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as FA;
 pose proof (second_premise C q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as FB end.
 rewrite local_size in EI,EO;cbn [nth] in EI,EO.
 eapply left_equality;[exact EO|].
 eapply right_equality;[apply multiplication;exact EI|].
 apply ArithmeticPairSquaring.binary_bound.
 - eapply prior;[apply under;exact PP| |exact FA].
   eapply right_equality;[exact EI|apply first_bound].
 - eapply prior;[apply under;exact PP| |exact FB].
   eapply right_equality;[exact EI|apply second_bound].
Defined.
End ArithmeticShiftPolynomialSteps.
Print Assumptions ArithmeticShiftPolynomialSteps.above_branch.
Print Assumptions ArithmeticShiftPolynomialSteps.node_branch.
