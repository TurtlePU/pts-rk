(** Prepend one existing WeakTarget to counted standard reduction.
    The head and standard tables remain fixed; the count increases exactly once. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticHeadPathProgram ArithmeticHeadPathRange
 ArithmeticStandardProgram ArithmeticStandardConstructors ArithmeticStandardZero ArithmeticStandardScopeSteps
 ArithmeticStandardBounds ArithmeticStandardPrependCore.
Module ArithmeticStandardPrepend.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticStandardBounds.ArithmeticStandardBounds ArithmeticStandardPrependCore.ArithmeticStandardPrependCore.
Definition leaf_branch G (variable:bool) N T V H W S n t w s j u
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CV:derives G (Le (limit N) V)) (CW:derives G (Le (limit N) W))
 (HW:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;s]))
 (BJ:derives G (Le (Succ j) N)) (BU:derives G (Le u N)) :
 branch (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) G W H (Succ V) S (Succ W)
 (ArithmeticStandardProgram.query n s j u) (ArithmeticStandardProgram.fact W S n t (Succ j) u).
Proof.
 pose proof (push 4 W G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticHeadPathProgram.model_rename in PMH.
 pose proof (push 4 W G _ MS) as PMS;unfold raise in PMS;rewrite ArithmeticStandardProgram.model_rename in PMS.
 pose proof (push 4 W G _ CV) as PCV;unfold raise in PCV;cbn [rename_formula] in PCV;rewrite limit_rename in PCV.
 pose proof (push 4 W G _ CW) as PCW;unfold raise in PCW;cbn [rename_formula] in PCW;rewrite limit_rename in PCW.
 pose proof (push 4 W G _ HW) as PHW;unfold raise in PHW;rewrite fact_rename in PHW;cbn [map rename_term] in PHW.
 pose proof (push 4 W G _ BJ) as PBJ;unfold raise in PBJ;cbn [rename_formula rename_term] in PBJ.
 pose proof (push 4 W G _ BU) as PBU;unfold raise in PBU;cbn [rename_formula rename_term] in PBU.
 unfold branch;rewrite ArithmeticStandardZero.leaf_size;unfold raise;rewrite ArithmeticStandardProgram.fact_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) H (Succ V) S (Succ W) Context
 [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [n;s;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) H (Succ V) S (Succ W) Context
 [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [n;s;j;u] 1 eq_refl (here _ _)) as ES;
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) H (Succ V) S (Succ W) Context
 [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [n;s;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) H (Succ V) S (Succ W) Context
 [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [n;s;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (external_premise C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) H (Succ V) S (Succ W)
 (ArithmeticStandardProgram.query n s j u) 0 Context [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite ArithmeticStandardZero.leaf_size in EN,ES,EJ,EU,PATH.
 match goal with |-derives ?C _=>assert (WEAK:derives C (fact (up 4 T) (Succ (up 4 N))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;up 4 t;up 4 w;Var 1])) end.
 { eapply ArithmeticFactTransport.transport;[|apply under;exact PHW].
   split;[apply symmetry;exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ES|exact tt]]]]. }
 match goal with |-derives ?C _=>
 assert (BC:derives C (Le (Succ (Var 2)) (up 4 N))) end.
 { eapply left_equality;[apply symmetry,successor;exact EJ|apply under;exact PBJ]. }
 match goal with |-derives ?C _=>assert (BO:derives C (Le (unary (if variable then TVar else TSort) (Var 3)) (up 4 N))) end.
 { eapply left_equality;[apply symmetry;exact EU|apply under;exact PBU]. }
 eapply ArithmeticStandardBounds.transport;[exact EN|apply eq_reflexivity|apply successor;exact EJ|exact EU|].
 eapply (ArithmeticStandardConstructors.leaf_intro _ _ _ _ _ variable (if variable then 1 else 0));
 [destruct variable;reflexivity|apply under;exact PMS| |].
 - eapply path_step;[apply under;exact PMH|apply under;exact PCV|exact WEAK|exact PATH|exact BC|exact BO].
 - eapply query_bound;[apply under;exact PCW|exact WEAK|exact BC|exact BO].
Defined.
Definition node_branch G q N T V H W S n t w s j u
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CV:derives G (Le (limit N) V)) (CW:derives G (Le (limit N) W))
 (HW:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;s]))
 (BJ:derives G (Le (Succ j) N)) (BU:derives G (Le u N)) :
 branch (ArithmeticStandardScopeSteps.rule q) G W H (Succ V) S (Succ W)
 (ArithmeticStandardProgram.query n s j u) (ArithmeticStandardProgram.fact W S n t (Succ j) u).
Proof.
 pose proof (push 9 W G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticHeadPathProgram.model_rename in PMH.
 pose proof (push 9 W G _ MS) as PMS;unfold raise in PMS;rewrite ArithmeticStandardProgram.model_rename in PMS.
 pose proof (push 9 W G _ CV) as PCV;unfold raise in PCV;cbn [rename_formula] in PCV;rewrite limit_rename in PCV.
 pose proof (push 9 W G _ CW) as PCW;unfold raise in PCW;cbn [rename_formula] in PCW;rewrite limit_rename in PCW.
 pose proof (push 9 W G _ HW) as PHW;unfold raise in PHW;rewrite fact_rename in PHW;cbn [map rename_term] in PHW.
 pose proof (push 9 W G _ BJ) as PBJ;unfold raise in PBJ;cbn [rename_formula rename_term] in PBJ.
 pose proof (push 9 W G _ BU) as PBU;unfold raise in PBU;cbn [rename_formula rename_term] in PBU.
 unfold branch;rewrite ArithmeticStandardScopeSteps.rule_size;unfold raise;rewrite ArithmeticStandardProgram.fact_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) H (Succ V) S (Succ W) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;s;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) H (Succ V) S (Succ W) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;s;j;u] 1 eq_refl (here _ _)) as ES;
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) H (Succ V) S (Succ W) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;s;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) H (Succ V) S (Succ W) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;s;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C (ArithmeticStandardScopeSteps.rule q) H (Succ V) S (Succ W)
 (ArithmeticStandardProgram.query n s j u) 0 Context [Var 0;Var 5;Var 3;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as LEFT;
 pose proof (recursive_premise C (ArithmeticStandardScopeSteps.rule q) H (Succ V) S (Succ W)
 (ArithmeticStandardProgram.query n s j u) 1 Context [next q (Var 0);Var 6;Var 4;Var 8] ltac:(cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as RIGHT;
 pose proof (external_premise C (ArithmeticStandardScopeSteps.rule q) H (Succ V) S (Succ W)
 (ArithmeticStandardProgram.query n s j u) 0 Context [Var 0;Var 1;Var 2;binary (tag q) (Var 5) (Var 6)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite ArithmeticStandardScopeSteps.rule_size in EN,ES,EJ,EU,LEFT,RIGHT,PATH.
 match goal with |-derives ?C _=>assert (WEAK:derives C (fact (up 9 T) (Succ (up 9 N))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;up 9 t;up 9 w;Var 1])) end.
 { eapply ArithmeticFactTransport.transport;[|apply under;exact PHW].
   split;[apply symmetry;exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ES|exact tt]]]]. }
 match goal with |-derives ?C _=>assert (BC:derives C (Le (Succ (Var 2)) (up 9 N))) end.
 { eapply transitive;[apply successor_monotone;eapply right_equality;[exact EJ|apply extend_right]|apply under;exact PBJ]. }
 match goal with |-derives ?C _=>assert (BO:derives C (Le (binary (tag q) (Var 7) (Var 8)) (up 9 N))) end.
 { eapply left_equality;[apply symmetry;exact EU|apply under;exact PBU]. }
 match goal with |-derives ?C _=>assert (BP:derives C (Le (binary (tag q) (Var 5) (Var 6)) (up 9 N))) end.
 { eapply ArithmeticHeadPathRange.target_bound;[apply under;exact PMH|exact PATH|].
   exact (weak_field _ (up 9 N) (up 9 T) (Var 0) (up 9 t) (up 9 w) (Var 1) 3 WEAK). }
 match goal with |-derives ?C _=>assert (BCnode:derives C (Le (Add (Succ (Var 2)) (Add (Var 3) (Var 4))) (up 9 N))) end.
 { eapply left_equality;[apply symmetry,successor_count;exact EJ|apply under;exact PBJ]. }
 eapply ArithmeticStandardBounds.transport;[exact EN|apply eq_reflexivity|apply successor_count;exact EJ|exact EU|].
 eapply (ArithmeticStandardConstructors.binary_intro _ _ _ _ _ q (match q with PiNode=>2|LamNode=>3|AppNode=>4 end));
 [destruct q;reflexivity|apply under;exact PMS|exact LEFT|exact RIGHT| |].
 - eapply path_step;[apply under;exact PMH|apply under;exact PCV|exact WEAK|exact PATH|exact BC|exact BP].
 - eapply query_bound;[apply under;exact PCW|exact WEAK|exact BCnode|exact BO].
Defined.
Definition one_step G N T V H W S n t w s j u
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CV:derives G (Le (limit N) V)) (CW:derives G (Le (limit N) W))
 (HW:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;s]))
 (BJ:derives G (Le (Succ j) N)) (BU:derives G (Le u N))
 (HF:derives G (ArithmeticStandardProgram.fact W S n s j u)) : derives G (ArithmeticStandardProgram.fact W S n t (Succ j) u).
Proof.
 eapply ArithmeticStandardProgram.cases;[|exact MS|exact HF].
 split;[exact (leaf_branch G false N T V H W S n t w s j u MH MS CV CW HW BJ BU)|].
 split;[exact (leaf_branch G true N T V H W S n t w s j u MH MS CV CW HW BJ BU)|].
 split;[exact (node_branch G PiNode N T V H W S n t w s j u MH MS CV CW HW BJ BU)|].
 split;[exact (node_branch G LamNode N T V H W S n t w s j u MH MS CV CW HW BJ BU)|].
 split;[exact (node_branch G AppNode N T V H W S n t w s j u MH MS CV CW HW BJ BU)|exact tt].
Defined.
End ArithmeticStandardPrepend.
Print Assumptions ArithmeticStandardPrepend.leaf_branch.
Print Assumptions ArithmeticStandardPrepend.one_step.
