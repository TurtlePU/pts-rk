From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion StructuralCodes ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticReadbackNodeCases ArithmeticReadbackFunctionSyntax ArithmeticReadbackParallelInduction ArithmeticReadbackParallelConstructors ArithmeticReadbackParallelAtomic ArithmeticReadbackParallelLeaves ArithmeticParallelPassObservation ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax ArithmeticRelativeHornArguments ArithmeticRelativeHornActions ArithmeticFusedZeroFrameWitnesses ArithmeticPairDeductions.
Module ArithmeticReadbackParallelCases.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld.ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion.ArithmeticReadbackParallelCriterion.
Import StructuralCodes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackParallelInduction.ArithmeticReadbackParallelInduction ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation op:=ArithmeticReadbackFunctionSyntax.op.
Section Original.
Variables (G:list formula) (p:nat->term) (n t d u:term).
Hypotheses (F:settings G p) (N:derives G (viewed p)) (I:derives G (before (property p) d)).
Definition case_for cl b:=branch cl G (p 0) (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (query (op b) [n;t;d;u]) (row p b n t u).
Local Ltac start cl b args k :=
 unfold case_for,branch,raise;rewrite row_rename;
 match goal with |-derives (?A::?C) _=>
 let m:=fresh "move" in
 pose proof (ArithmeticFusedZeroFrameWitnesses.raised k (p 0) G A) as m;
 pose proof (lift _ _ _ _ m F) as ff;pose proof (m _ N) as nn;rewrite viewed_rename in nn;
 pose proof (m _ I) as ih;rewrite before_rename,property_rename in ih;
 pose proof (argument (A::C) cl (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (slot (op b)) args [n;t;d;u] 0 eq_refl (here _ _)) as E0;
 pose proof (argument (A::C) cl (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (slot (op b)) args [n;t;d;u] 1 eq_refl (here _ _)) as E1;
 pose proof (argument (A::C) cl (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (slot (op b)) args [n;t;d;u] 2 eq_refl (here _ _)) as E2;
 pose proof (argument (A::C) cl (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (slot (op b)) args [n;t;d;u] 3 eq_refl (here _ _)) as E3;
 cbn [nth] in E0,E1,E2,E3 end.
Local Ltac transport E0 E1 E3:=eapply ArithmeticReadbackParallelAtomic.retarget;[exact E0|exact E1|exact E3|].
Local Ltac raw cl b j op0 args :=
 match goal with |-derives ?K _=>exact (recursive_premise K cl (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (query (op b) [n;t;d;u]) j (slot op0) args ltac:(cbn;lia) eq_refl (here _ _)) end.
Definition sort:case_for read_sort false.
Proof. start read_sort false [Var 0;unary TSort (Var 1);atom TSort;unary TSort (Var 1)] 2;transport E0 E1 E3;exact (ArithmeticReadbackParallelAtomic.leaf_row _ _ (Var 0) false (Var 1) ff). Defined.
Definition variable:case_for read_variable false.
Proof. start read_variable false [Var 0;unary TVar (Var 1);atom TVar;unary TVar (Var 1)] 2;transport E0 E1 E3;exact (ArithmeticReadbackParallelAtomic.leaf_row _ _ (Var 0) true (Var 1) ff). Defined.
Definition atomic:case_for read_atomic true.
Proof. start read_atomic true [Var 0;Var 1;unary CVar (Var 2);Var 3] 4;transport E0 E1 E3;apply ArithmeticReadbackParallelAtomic.promote.
 eapply (child _ _ false _ _ (Var 2) _ (up 4 d));[exact ih|eapply right_equality;[exact E2|apply ArithmeticPairDeductions.right_bound]|raw read_atomic true 0 ReadA [Var 0;Var 1;Var 2;Var 3]].
Defined.
Definition node q:case_for (ArithmeticReadbackNodeCases.clause q) (ArithmeticReadbackNodeCases.normal q).
Proof.
 destruct q;
 first [start read_product false (ArithmeticReadbackNodeCases.arguments PiNode) 7|start read_lambda true (ArithmeticReadbackNodeCases.arguments LamNode) 7|start read_application false (ArithmeticReadbackNodeCases.arguments AppNode) 7];
 transport E0 E1 E3;
 let make q0 cl b:=
 match goal with |-derives ?K _=>
 pose proof (ArithmeticReadbackNodeCases.first_premise K q0 (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (query (op b) [n;t;d;u]) (here _ _)) as ca;
 pose proof (ArithmeticReadbackNodeCases.second_premise K q0 (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (query (op b) [n;t;d;u]) (here _ _)) as cb;
 eapply (ArithmeticReadbackParallelConstructors.node K _ q0 (Var 0) (Var 1) (Var 2) (Var 5) (Var 6) (Var 3) (Var 4));[exact ff|exact nn|exact ca|exact cb|eapply (child _ _ _ _ _ _ _ _ ih);[eapply right_equality;[exact E2|apply first_bound]|exact ca]|eapply (child _ _ _ _ _ _ _ _ ih);[eapply right_equality;[exact E2|apply second_bound]|exact cb]] end
 in first [make PiNode read_product false|make LamNode read_lambda true|make AppNode read_application false].
Defined.
End Original.
End ArithmeticReadbackParallelCases.
Print Assumptions ArithmeticReadbackParallelCases.node.
