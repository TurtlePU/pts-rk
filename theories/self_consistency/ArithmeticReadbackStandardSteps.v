(** Every literal original readback clause constructs a counted standard
    witness. Recursive uses strictly descend on the original certificate code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackLeafSteps
 ArithmeticReadbackStandardParameters ArithmeticReadbackStandardSetup ArithmeticReadbackStandardOutput
 ArithmeticReadbackStandardSyntax ArithmeticReadbackStandardAssembly.
Module ArithmeticReadbackStandardSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticPairDeductions.ArithmeticPairDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax
 ArithmeticReadbackStandardParameters.ArithmeticReadbackStandardParameters ArithmeticReadbackStandardSetup.ArithmeticReadbackStandardSetup
 ArithmeticReadbackStandardOutput.ArithmeticReadbackStandardOutput ArithmeticReadbackStandardSyntax.ArithmeticReadbackStandardSyntax.
Definition atomic_step G P n t d u (HM:derives G (conditions P))
 (HP:derives G (before (property P) d)) (HI:derives G (inputs P n t d u)) :
 branch read_atomic G (source_bound P) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (query ReadN [n;t;d;u]) (result P true n t d u).
Proof.
 pose proof (push 4 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (source_bound P) G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (push 4 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (read_atomic) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot ReadN) ([Var 0;Var 1;unary CVar (Var 2);Var 3]) [n;t;d;u] 0 (eq_refl) (here _ _)) as EN;
 pose proof (argument C (read_atomic) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot ReadN) ([Var 0;Var 1;unary CVar (Var 2);Var 3]) [n;t;d;u] 1 (eq_refl) (here _ _)) as ET;
 pose proof (argument C (read_atomic) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot ReadN) ([Var 0;Var 1;unary CVar (Var 2);Var 3]) [n;t;d;u] 2 (eq_refl) (here _ _)) as ED;
 pose proof (argument C (read_atomic) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot ReadN) ([Var 0;Var 1;unary CVar (Var 2);Var 3]) [n;t;d;u] 3 (eq_refl) (here _ _)) as EU;
 pose proof (recursive_premise C read_atomic (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (query ReadN [n;t;d;u]) 0 (slot ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as CHILD
 end.
 eapply fields_equal;[exact EN|exact ET|exact ED|exact EU|].
 eapply ArithmeticReadbackStandardAssembly.atomic;[apply under;exact PM| |].
 { eapply inputs_equal;[apply symmetry;exact EN|apply symmetry;exact ET|apply symmetry;exact ED|apply symmetry;exact EU|apply under;exact PI]. }
 eapply (use_one _ false);[eapply prior_one;[apply under;exact PP|eapply right_equality;[exact ED|apply right_bound]]|exact CHILD].
Defined.
Definition expansion_step G P n t d u (HM:derives G (conditions P))
 (HP:derives G (before (property P) d)) (HI:derives G (inputs P n t d u)) :
 branch read_expand G (source_bound P) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (query ReadN [n;t;d;u]) (result P true n t d u).
Proof.
 pose proof (push 6 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 6 (source_bound P) G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (push 6 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (read_expand) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot ReadN) ([Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4]) [n;t;d;u] 0 (eq_refl) (here _ _)) as EN;
 pose proof (argument C (read_expand) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot ReadN) ([Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4]) [n;t;d;u] 1 (eq_refl) (here _ _)) as ET;
 pose proof (argument C (read_expand) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot ReadN) ([Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4]) [n;t;d;u] 2 (eq_refl) (here _ _)) as ED;
 pose proof (argument C (read_expand) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot ReadN) ([Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4]) [n;t;d;u] 3 (eq_refl) (here _ _)) as EU;
 pose proof (recursive_premise C read_expand (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (query ReadN [n;t;d;u]) 0 (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WEAK;
 pose proof (recursive_premise C read_expand (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (query ReadN [n;t;d;u]) 1 (slot ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as CHILD
 end.
 eapply fields_equal;[exact EN|exact ET|exact ED|exact EU|].
 eapply ArithmeticReadbackStandardAssembly.expansion;[apply under;exact PM| |exact WEAK|].
 { eapply inputs_equal;[apply symmetry;exact EN|apply symmetry;exact ET|apply symmetry;exact ED|apply symmetry;exact EU|apply under;exact PI]. }
 eapply (use_one _ true);[eapply prior_one;[apply under;exact PP|eapply right_equality;[exact ED|apply second_bound]]|exact CHILD].
Defined.
Definition node_step G q P n t d u (HM:derives G (conditions P))
 (HP:derives G (before (property P) d)) (HI:derives G (inputs P n t d u)) :
 branch (ArithmeticReadbackNodeCases.clause q) G (source_bound P) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (query (op (ArithmeticReadbackNodeCases.normal q)) [n;t;d;u]) (result P (ArithmeticReadbackNodeCases.normal q) n t d u).
Proof.
 pose proof (push 7 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (source_bound P) G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (push 7 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch;rewrite ArithmeticReadbackNodeCases.local_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticReadbackNodeCases.clause q) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot (op (ArithmeticReadbackNodeCases.normal q))) (ArithmeticReadbackNodeCases.arguments q) [n;t;d;u] 0 (ArithmeticReadbackNodeCases.head_exact q) (here _ _)) as EN;
 pose proof (argument C (ArithmeticReadbackNodeCases.clause q) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot (op (ArithmeticReadbackNodeCases.normal q))) (ArithmeticReadbackNodeCases.arguments q) [n;t;d;u] 1 (ArithmeticReadbackNodeCases.head_exact q) (here _ _)) as ET;
 pose proof (argument C (ArithmeticReadbackNodeCases.clause q) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot (op (ArithmeticReadbackNodeCases.normal q))) (ArithmeticReadbackNodeCases.arguments q) [n;t;d;u] 2 (ArithmeticReadbackNodeCases.head_exact q) (here _ _)) as ED;
 pose proof (argument C (ArithmeticReadbackNodeCases.clause q) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot (op (ArithmeticReadbackNodeCases.normal q))) (ArithmeticReadbackNodeCases.arguments q) [n;t;d;u] 3 (ArithmeticReadbackNodeCases.head_exact q) (here _ _)) as EU;
 pose proof (ArithmeticReadbackNodeCases.first_premise C q (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (query (op (ArithmeticReadbackNodeCases.normal q)) [n;t;d;u]) (here _ _)) as LEFT;
 pose proof (ArithmeticReadbackNodeCases.second_premise C q (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (query (op (ArithmeticReadbackNodeCases.normal q)) [n;t;d;u]) (here _ _)) as RIGHT
 end.
 cbn [ArithmeticReadbackNodeCases.arguments nth] in EN,ET,ED,EU;rewrite ArithmeticReadbackNodeCases.local_size in EN,ET,ED,EU.
 eapply fields_equal;[exact EN|exact ET|exact ED|exact EU|].
 eapply (ArithmeticReadbackStandardAssembly.node _ q);[apply under;exact PM| | |].
 { eapply inputs_equal;[apply symmetry;exact EN|apply symmetry;exact ET|apply symmetry;exact ED|apply symmetry;exact EU|apply under;exact PI]. }
 - eapply (use_one _ (ArithmeticReadbackNodeCases.first_normal q));[eapply prior_one;
   [apply under;exact PP|eapply right_equality;[exact ED|apply first_bound]]|exact LEFT].
 - eapply (use_one _ true);[eapply prior_one;[apply under;exact PP|eapply right_equality;[exact ED|apply second_bound]]|exact RIGHT].
Defined.
Definition leaf_step G (variable:bool) P n t d u (HM:derives G (conditions P)) (HI:derives G (inputs P n t d u)) :
 branch (ArithmeticReadbackLeafSteps.clause variable) G (source_bound P) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (query ReadA [n;t;d;u]) (result P false n t d u).
Proof.
 pose proof (push 2 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (source_bound P) G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 unfold branch;rewrite ArithmeticReadbackLeafSteps.local_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticReadbackLeafSteps.clause variable) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot ReadA) (ArithmeticReadbackLeafSteps.arguments variable) [n;t;d;u] 0 (ArithmeticReadbackLeafSteps.head_exact variable) (here _ _)) as EN;
 pose proof (argument C (ArithmeticReadbackLeafSteps.clause variable) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot ReadA) (ArithmeticReadbackLeafSteps.arguments variable) [n;t;d;u] 1 (ArithmeticReadbackLeafSteps.head_exact variable) (here _ _)) as ET;
 pose proof (argument C (ArithmeticReadbackLeafSteps.clause variable) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot ReadA) (ArithmeticReadbackLeafSteps.arguments variable) [n;t;d;u] 2 (ArithmeticReadbackLeafSteps.head_exact variable) (here _ _)) as ED;
 pose proof (argument C (ArithmeticReadbackLeafSteps.clause variable) (base_table P) (base_width P) (source_table P) (Succ (source_bound P))
 (slot ReadA) (ArithmeticReadbackLeafSteps.arguments variable) [n;t;d;u] 3 (ArithmeticReadbackLeafSteps.head_exact variable) (here _ _)) as EU
 end.
 cbn [ArithmeticReadbackLeafSteps.arguments nth] in EN,ET,ED,EU;rewrite ArithmeticReadbackLeafSteps.local_size in EN,ET,ED,EU.
 eapply fields_equal;[exact EN|exact ET|exact ED|exact EU|].
 eapply (ArithmeticReadbackStandardAssembly.leaf _ _ variable);[apply under;exact PM|].
 { eapply inputs_equal;[apply symmetry;exact EN|apply symmetry;exact ET|apply symmetry;exact ED|apply symmetry;exact EU|apply under;exact PI]. }
Defined.
End ArithmeticReadbackStandardSteps.
Print Assumptions ArithmeticReadbackStandardSteps.atomic_step.
Print Assumptions ArithmeticReadbackStandardSteps.expansion_step.
Print Assumptions ArithmeticReadbackStandardSteps.node_step.
Print Assumptions ArithmeticReadbackStandardSteps.leaf_step.
