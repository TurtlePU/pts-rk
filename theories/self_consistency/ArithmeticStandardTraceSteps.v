(** Every literal standard-reduction clause constructs its actual readback.
    Recursive uses are justified by strict child target-code bounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticHornProofs
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticStandardProgram ArithmeticStandardZero ArithmeticStandardScopeSteps
 ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup ArithmeticStandardTraceSyntax ArithmeticStandardTraceBudget ArithmeticStandardTraceEquality
 ArithmeticStandardTraceViews ArithmeticStandardTraceLeaves ArithmeticStandardTraceAssembly.
Module ArithmeticStandardTraceSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHornProofs.ArithmeticHornProofs ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup.ArithmeticStandardTraceSetup
 ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax ArithmeticStandardTraceBudget.ArithmeticStandardTraceBudget.
Definition leaf_branch G P variable n t j u (HC:derives G (conditions P)) (HN:derives G (normal P n u))
 (HQ:derives G (Le (budget j u) (seed P))) :
 branch (ArithmeticStandardProgram.leaf (ArithmeticStandardTraceLeaves.leaf_tag variable)) G (standard_bound P) (path_table P) (Succ (path_bound P))
 (standard_table P) (Succ (standard_bound P)) (ArithmeticStandardProgram.query n t j u) (output P n t j u).
Proof.
 pose proof (push 4 (standard_bound P) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 4 (standard_bound P) G _ HN) as PN;unfold raise in PN;rewrite normal_rename in PN.
 pose proof (push 4 (standard_bound P) G _ HQ) as PQ;unfold raise in PQ;cbn [rename_formula] in PQ;rewrite budget_rename in PQ.
 unfold branch;rewrite ArithmeticStandardZero.leaf_size;unfold raise;rewrite output_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticStandardProgram.leaf (ArithmeticStandardTraceLeaves.leaf_tag variable)) (path_table P) (Succ (path_bound P)) (standard_table P) (Succ (standard_bound P)) Context
 [Var 0;Var 1;Var 2;unary (ArithmeticStandardTraceLeaves.leaf_tag variable) (Var 3)] [n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticStandardProgram.leaf (ArithmeticStandardTraceLeaves.leaf_tag variable)) (path_table P) (Succ (path_bound P)) (standard_table P) (Succ (standard_bound P)) Context
 [Var 0;Var 1;Var 2;unary (ArithmeticStandardTraceLeaves.leaf_tag variable) (Var 3)] [n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticStandardProgram.leaf (ArithmeticStandardTraceLeaves.leaf_tag variable)) (path_table P) (Succ (path_bound P)) (standard_table P) (Succ (standard_bound P)) Context
 [Var 0;Var 1;Var 2;unary (ArithmeticStandardTraceLeaves.leaf_tag variable) (Var 3)] [n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C (ArithmeticStandardProgram.leaf (ArithmeticStandardTraceLeaves.leaf_tag variable)) (path_table P) (Succ (path_bound P)) (standard_table P) (Succ (standard_bound P)) Context
 [Var 0;Var 1;Var 2;unary (ArithmeticStandardTraceLeaves.leaf_tag variable) (Var 3)] [n;t;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (external_premise C (ArithmeticStandardProgram.leaf (ArithmeticStandardTraceLeaves.leaf_tag variable)) (path_table P) (Succ (path_bound P)) (standard_table P) (Succ (standard_bound P))
 (ArithmeticStandardProgram.query n t j u) 0 Context [Var 0;Var 1;Var 2;unary (ArithmeticStandardTraceLeaves.leaf_tag variable) (Var 3)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite ArithmeticStandardZero.leaf_size in EN,ET,EJ,EU,PATH.
 eapply ArithmeticStandardTraceEquality.fields_equal;[exact EN|exact ET|exact EJ|exact EU|].
 eapply ArithmeticStandardTraceLeaves.leaf;[apply under;exact PC|exact PATH| |].
 - eapply transport;[|apply under;exact PN].
   split;[apply symmetry;exact EN|split;[apply symmetry;exact EU|exact tt]].
 - eapply left_equality;[apply symmetry,ArithmeticStandardTraceEquality.budget_equal;[exact EJ|exact EU]|apply under;exact PQ].
Defined.
Definition node_branch G P q n t j u (HC:derives G (conditions P))
 (HN:derives G (normal P n u)) (HQ:derives G (Le (budget j u) (seed P)))
 (HP:derives G (before (property P) u)) :
 branch (ArithmeticStandardScopeSteps.rule q) G (standard_bound P) (path_table P) (Succ (path_bound P))
 (standard_table P) (Succ (standard_bound P)) (ArithmeticStandardProgram.query n t j u) (output P n t j u).
Proof.
 pose proof (push 9 (standard_bound P) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 9 (standard_bound P) G _ HN) as PN;unfold raise in PN;rewrite normal_rename in PN.
 pose proof (push 9 (standard_bound P) G _ HQ) as PQ;unfold raise in PQ;cbn [rename_formula] in PQ;rewrite budget_rename in PQ.
 pose proof (push 9 (standard_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch;rewrite ArithmeticStandardScopeSteps.rule_size;unfold raise;rewrite output_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) (path_table P) (Succ (path_bound P)) (standard_table P) (Succ (standard_bound P)) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) (path_table P) (Succ (path_bound P)) (standard_table P) (Succ (standard_bound P)) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) (path_table P) (Succ (path_bound P)) (standard_table P) (Succ (standard_bound P)) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) (path_table P) (Succ (path_bound P)) (standard_table P) (Succ (standard_bound P)) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C (ArithmeticStandardScopeSteps.rule q) (path_table P) (Succ (path_bound P)) (standard_table P) (Succ (standard_bound P))
 (ArithmeticStandardProgram.query n t j u) 0 Context [Var 0;Var 5;Var 3;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as LEFT;
 pose proof (recursive_premise C (ArithmeticStandardScopeSteps.rule q) (path_table P) (Succ (path_bound P)) (standard_table P) (Succ (standard_bound P))
 (ArithmeticStandardProgram.query n t j u) 1 Context [next q (Var 0);Var 6;Var 4;Var 8] ltac:(cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as RIGHT;
 pose proof (external_premise C (ArithmeticStandardScopeSteps.rule q) (path_table P) (Succ (path_bound P)) (standard_table P) (Succ (standard_bound P))
 (ArithmeticStandardProgram.query n t j u) 0 Context [Var 0;Var 1;Var 2;binary (tag q) (Var 5) (Var 6)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite ArithmeticStandardScopeSteps.rule_size in EN,ET,EJ,EU,LEFT,RIGHT,PATH.
 match goal with |-derives ?C _=>assert (CH:derives C (ArithmeticStandardTraceViews.child_views q (up_parameters 9 P) (Var 0) (Var 7) (Var 8))) end.
 { eapply ArithmeticStandardTraceViews.children;[apply under;exact PC|].
   eapply transport;[|apply under;exact PN].
   split;[apply symmetry;exact EN|split;[apply symmetry;exact EU|exact tt]]. }
 match goal with |-derives ?C _=>assert (BUDGET:derives C
 (Le (budget (Add (Var 2) (Add (Var 3) (Var 4))) (binary (tag q) (Var 7) (Var 8))) (up 9 (seed P)))) end.
 { eapply left_equality;[apply symmetry,ArithmeticStandardTraceEquality.budget_equal;[exact EJ|exact EU]|apply under;exact PQ]. }
 eapply ArithmeticStandardTraceEquality.fields_equal;[exact EN|exact ET|exact EJ|exact EU|].
 eapply ArithmeticStandardTraceAssembly.node;[apply under;exact PC|exact RIGHT|exact CH|exact PATH|exact BUDGET| |].
 - eapply use_at;
   [eapply prior;[apply under;exact PP|eapply right_equality;[exact EU|apply first_bound]]|
    exact LEFT|eapply and_left;exact CH|].
   eapply transitive;[apply monotone;[apply first_count|apply forget_successor,first_bound]|exact BUDGET].
 - eapply use_at;
   [eapply prior;[apply under;exact PP|eapply right_equality;[exact EU|apply second_bound]]|
    exact RIGHT|eapply and_left;eapply and_right;exact CH|].
   eapply transitive;[apply monotone;[apply second_count|apply forget_successor,second_bound]|exact BUDGET].
Defined.
End ArithmeticStandardTraceSteps.
Print Assumptions ArithmeticStandardTraceSteps.leaf_branch.
Print Assumptions ArithmeticStandardTraceSteps.node_branch.
