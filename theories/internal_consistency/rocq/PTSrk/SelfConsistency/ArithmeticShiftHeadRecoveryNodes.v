(** Recursive Shift recovery uses the parent query ceiling, even below
    binders. The original child queries already lie below the parent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticDomainDeductions ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticCallSyntax ArithmeticCallArguments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHornCases ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseArguments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors
 ArithmeticShiftConstructors ArithmeticShiftCallBounds ArithmeticScopePolynomialRecovery ArithmeticShiftHeadRecoverySyntax.
Module ArithmeticShiftHeadRecoveryNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallArguments.ArithmeticCallArguments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticShiftHeadRecoverySyntax.ArithmeticShiftHeadRecoverySyntax.
Definition node_branch G q B R W T D t k u
 (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (ArithmeticScopePolynomialRecovery.capacity D) W))
 (HP:derives G (before (property B R W T D) t))
 (HB:derives G (Le (invoke Shift [k;t;u]) D)) :
 branch (clause q) G B R (Succ B) (invoke Shift [k;t;u]) (fact T (Succ W) Shift [k;t;u]).
Proof.
 pose proof (push 5 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 5 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticScopePolynomialRecovery.capacity_rename in PC.
 pose proof (push 5 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 5 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch;rewrite local_size;unfold raise;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (clause q) R (Succ B) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 0 (head_exact q) (here _ _)) as EK;
 pose proof (argument C (clause q) R (Succ B) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 1 (head_exact q) (here _ _)) as ET;
 pose proof (argument C (clause q) R (Succ B) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 2 (head_exact q) (here _ _)) as EU;
 pose proof (first_premise C q R (Succ B) (invoke Shift [k;t;u]) (here _ _)) as FA;
 pose proof (second_premise C q R (Succ B) (invoke Shift [k;t;u]) (here _ _)) as FB;
 assert (HD:derives C (Le (invoke Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)]) (up 5 D))) end.
 { rewrite local_size in EK,ET,EU;cbn [nth] in EK,ET,EU.
   eapply query_equal;[apply symmetry;exact EK|apply symmetry;exact ET|apply symmetry;exact EU|relax PB]. }
 rewrite local_size in EK,ET,EU;cbn [nth] in EK,ET,EU.
 eapply three_equal;[exact EK|exact ET|exact EU|].
 eapply ArithmeticShiftConstructors.node;[relax PT| | |].
 - eapply prior;[relax PP| |exact FA|].
   + eapply right_equality;[exact ET|apply first_bound].
   + eapply transitive;[apply ArithmeticShiftCallBounds.first_call|exact HD].
 - eapply prior;[relax PP| |exact FB|].
   + eapply right_equality;[exact ET|apply second_bound].
   + eapply transitive;[apply ArithmeticShiftCallBounds.second_call|exact HD].
 - eapply transitive;[exact HD|apply ArithmeticScopePolynomialRecovery.data_cover;relax PC].
Defined.
End ArithmeticShiftHeadRecoveryNodes.
Print Assumptions ArithmeticShiftHeadRecoveryNodes.node_branch.
