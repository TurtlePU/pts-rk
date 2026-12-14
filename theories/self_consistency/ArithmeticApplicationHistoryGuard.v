(** If the terminal function is neutral, every earlier function digit is
    non-lambda. Trim the original table at that digit. A lambda there would
    project a lambda with the same outer constructor at the terminal digit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation
 ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile ArithmeticNormalHistoryTraversal ArithmeticProductResidualHistories ArithmeticReadbackParallelDigits
 ArithmeticBoundedDigits ArithmeticFormulaActions ArithmeticGreedyProductProjection ArithmeticDomainSyntax.
Module ArithmeticApplicationHistoryGuard.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Theorem prefix G p n t y l (M:derives G (frame p)) (H:derives G (pre (p 0)(p 5) n t y l)) (L:derives G (lam t)):derives G (lam y).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact L];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 match goal with |-derives (?V::?F) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G t V) end.
 pose proof (m _ M) as mm;rewrite frame_rename in mm.
 pose proof (m _ H) as hh;rewrite ArithmeticLambdaWorkerProfile.prefix_rename in hh.
 eapply (ArithmeticProductResidualHistories.Binder.from_prefix true _ (ren (fun i=>2+i) p) (rn (fun i=>2+i) n)(Var 1)(Var 0)(rn (fun i=>2+i) t)(rn (fun i=>2+i) y)(rn (fun i=>2+i) l));
 [exact mm|apply here|exact hh|].
 intros J f q a b X Y e F B;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 eapply ArithmeticTypedShiftLambda.shape_equal;[apply ArithmeticEquality.symmetry;eapply and_left;exact B|apply ArithmeticTypedEnvironment.lambda_intro].
Qed.
Theorem guard G p n t y l X (M:derives G (frame p)) (H:derives G (hist (p 0)(p 5) n t y l X)) (N:derives G (Not (lam y))):
 ArithmeticReadbackParallelDigits.guard G p AppNode l X.
Proof.
 intros J f m i x I D;pose proof (m _ M) as mm;rewrite frame_rename in mm.
 pose proof (m _ H) as hh;rewrite ArithmeticNormalHistorySyntax.history_rename in hh.
 pose proof (m _ N) as nn;change (derives J (Imp (rename_formula f (lam y)) Bot)) in nn;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in nn.
 pose proof (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ hh) as rows.
 pose proof (ArithmeticLambdaWorkerProfile.trim J (rn f (p 0))(rn f (p 5))(rn f n)(rn f X) i x (rn f y)
 (transitive _ _ _ _ I (ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ hh)) (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ hh) D (ArithmeticNormalHistoryTraversal.shorten _ _ _ _ _ _ _ I rows)) as h.
 apply imp_intro;eapply imp_elim;[apply under;exact nn|eapply (prefix _ (ren f p) _ _ _ _);[apply under;exact mm|apply under;exact h|apply here]].
Qed.
Theorem application G p q r n t f x v a b l L U V
 (P:derives G (frame p)) (Q:derives G (frame q)) (R:derives G (frame r))
 (H:derives G (hist (p 0)(p 5) n t v l L)) (F:derives G (hist (q 0)(q 5) n f a l U)) (A:derives G (hist (r 0)(r 5) n x b l V))
 (E:derives G (Eq t (binary TApp f x))) (N:derives G (Not (lam a))):derives G (Eq v (binary TApp a b)).
Proof.
 eapply (ArithmeticReadbackParallelDigits.aligned G p q r AppNode n l L U V Zero v a b v a b t f x);
 [exact P|exact Q|exact R|exact H|exact F|exact A|apply zero|eapply ArithmeticNormalHistorySyntax.initial;exact H|
 eapply ArithmeticNormalHistorySyntax.initial;exact F|eapply ArithmeticNormalHistorySyntax.initial;exact A|exact E|eapply guard;[exact Q|exact F|exact N]].
Qed.
End ArithmeticApplicationHistoryGuard.
Print Assumptions ArithmeticApplicationHistoryGuard.guard.
Print Assumptions ArithmeticApplicationHistoryGuard.application.
