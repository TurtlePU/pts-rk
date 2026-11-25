(** Strip a contraction in function position against the actual
    superdevelopment of the application. Only the function certificate
    recurs, including when that function develops to a lambda. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticBinaryConstructors ArithmeticWorkerBodyParallelProgram ArithmeticWeakTargetModelRecovery ArithmeticSuperdevelopmentTriangleNode
 ArithmeticGuardedWeakStripClock ArithmeticGuardedWeakStripBranches ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadResidual
 ArithmeticFusedSymbolicHeadOperations ArithmeticFusedSymbolicHeadAppView ArithmeticFusedSymbolicHeadFunction ArithmeticFusedSymbolicHeadOriginal ArithmeticParallelPassObservation.
Module ArithmeticGuardedWeakStripFunction.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation app:=(binary TApp). Local Abbreviation up:=(unary SAppLeft).
Local Abbreviation result:=ArithmeticFusedSymbolicHeadResidual.result.
Theorem rule:ArithmeticGuardedWeakStripBranches.function_rule.
Proof.
 intros G p n f a j g x tab prev w argScope i.
 pose (M:=ArithmeticFusedSymbolicHeadOriginal.observer _ _ tab);pose (old:=ArithmeticFusedSymbolicHeadOriginal.weak _ _ _ _ _ _ _ tab i).
 pose (whole:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ i)))).
 eapply (ArithmeticFusedSymbolicHeadAppView.eliminate G (p 6)p n f a x _ M whole);
 [intros J h m eq|intros J h m F A eq op arg|intros J h m C D A op arg sub];
 rewrite ArithmeticFusedSymbolicHeadResidual.result_ren,ArithmeticArgumentPruning.unary_rename,binary_rename;
 pose proof (m _ M) as st;rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in st;
 pose proof (m _ i) as inp;rewrite ArithmeticGuardedWeakStripClock.inputs_ren,!binary_rename,ArithmeticArgumentPruning.unary_rename in inp;
 pose proof (m _ old) as o;unfold ArithmeticFusedSymbolicHeadStore.action in o;rewrite ArithmeticWeakTargetModelRecovery.weak_rename,!binary_rename,ArithmeticArgumentPruning.unary_rename in o;
 pose (width:=and_left _ _ _ (and_right _ _ _ inp)).
 - eapply ArithmeticFusedSymbolicHeadAppView.output;[exact eq|eapply ArithmeticFusedSymbolicHeadFunction.identity;[exact st|exact width|exact o]].
 - pose proof (m _ prev) as pr;rewrite ArithmeticGuardedWeakStripClock.prev_ren,ArithmeticArgumentPruning.unary_rename in pr.
   pose proof (m _ w) as wc;rewrite ArithmeticWeakTargetModelRecovery.weak_rename in wc.
   eapply ArithmeticFusedSymbolicHeadAppView.output;[exact eq|].
   eapply ArithmeticFusedSymbolicHeadFunction.keep;[exact st|exact width|eapply and_left;do 2 eapply and_right;exact inp|exact o| |exact arg|].
   + eapply ArithmeticSuperdevelopmentTriangleNode.output;[apply symmetry;exact eq|do 4 eapply and_right;exact inp].
   + exact (ArithmeticGuardedWeakStripBranches.child _ _ _ _ _ _ _ _ _ pr wc inp op).
 - pose proof (m _ prev) as pr;rewrite ArithmeticGuardedWeakStripClock.prev_ren,ArithmeticArgumentPruning.unary_rename in pr.
   pose proof (m _ w) as wc;rewrite ArithmeticWeakTargetModelRecovery.weak_rename in wc.
   eapply ArithmeticFusedSymbolicHeadFunction.fire;[exact st|exact width|exact o|exact arg|exact sub|].
   exact (ArithmeticGuardedWeakStripBranches.child _ _ _ _ _ _ _ _ _ pr wc inp op).
Qed.
End ArithmeticGuardedWeakStripFunction.
Print Assumptions ArithmeticGuardedWeakStripFunction.rule.
