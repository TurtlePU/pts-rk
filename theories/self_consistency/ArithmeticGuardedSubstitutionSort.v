(** A sort survives a hereditary single substitution at every worker grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryFunctionLeaves
 ArithmeticFusedBinderAssembly ArithmeticWorkerBodyZeroProjection ArithmeticRelativeHornCases ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
 ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticGuardedArgumentWorker.
Module ArithmeticGuardedSubstitutionSort.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula.
Definition fixed G N r k n c u v (M:derives G (conditions N))
 (Z:derives G (ArithmeticHereditaryFacts.fact (worker_table N)(Succ(worker_bound N)) SubstituteForm [r;k;n;unary TSort c;u;v])):derives G (Eq v (unary TSort c)).
Proof.
 eapply (ArithmeticHereditaryFacts.cases _ SubstituteForm (worker_bound N)(syntax_table N)(Succ(syntax_bound N))(worker_table N)(Succ(worker_bound N)) [r;k;n;unary TSort c;u;v]);[|exact (worker_model _ _ M)|exact Z]. split;[|exact tt].
 pose proof (push 7 (worker_bound N) G _ M) as pm;unfold raise in pm;rewrite conditions_rename in pm.
 unfold branch,raise;cbn [rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 let args:=constr:([Var 0;Var 1;Var 2;Var 3;Var 4;Var 5]) in
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [r;k;n;unary TSort c;u;v] 3 et;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [r;k;n;unary TSort c;u;v] 5 ev.
 ArithmeticWorkerBodyZeroProjection.recursive_at substitute_form 1 Replace [Var 0;Add (Var 1)(Var 2);Var 6;Var 3;Var 5] hr.
 eapply transitivity;[apply symmetry;exact ev|apply symmetry].
 eapply (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker (up_parameters 7 N)) (Var 0)(Add (Var 1)(Var 2))(Var 6)).
 - apply ArithmeticFusedBinderAssembly.functional,under;exact pm.
 - eapply ArithmeticFactTransport.transport;[|exact hr]. unfold up in et;rewrite ArithmeticArgumentPruning.unary_rename in et;repeat first [split|apply eq_reflexivity|exact tt|exact et].
Qed.
Definition determines G N n U c (M:derives G (conditions N)):ArithmeticGuardedArgumentWorker.determines G N n U (unary TSort c)(unary TSort c).
Proof. intros J f v mv H;rewrite ArithmeticArgumentPruning.unary_rename in H|-*;eapply fixed;[pose proof (mv _ M) as p;rewrite conditions_rename in p;exact p|exact H]. Qed.
End ArithmeticGuardedSubstitutionSort.
Print Assumptions ArithmeticGuardedSubstitutionSort.fixed.
