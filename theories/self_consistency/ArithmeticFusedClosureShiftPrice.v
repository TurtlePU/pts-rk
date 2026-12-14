(** A fixed polynomial charge for transporting an already captured
    environment. Its input is the prepaid reset width, never a worker or
    observer code selected by the transport itself. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticHereditaryProgram ArithmeticCallSyntax
 ArithmeticFusedZeroSelection ArithmeticUniformRawReplacement ArithmeticPolynomialEnvironmentBounds
 ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticEnvironmentShiftRecovery ArithmeticEnvironmentLookupShiftConstruction.
Module ArithmeticFusedClosureShiftPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions.
Definition seed b:=ArithmeticFusedZeroSelection.sum [b;ArithmeticUniformRawReplacement.data_limit b;
 ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [b;b;b];ArithmeticPolynomialEnvironmentBounds.worker b].
Definition cost b:=let D:=seed b in ArithmeticFusedZeroSelection.sum [D;
 ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit D;ArithmeticEnvironmentShiftRecovery.syntax_limit D;
 ArithmeticEnvironmentLookupShiftConstruction.limit D;ArithmeticPolynomialEnvironmentBounds.original D;
 ArithmeticPolynomialEnvironmentBounds.worker D].
Lemma seed_ren b f:rename_term f (seed b)=seed (rename_term f b).
Proof. unfold seed,ArithmeticFusedZeroSelection.sum;cbn [fold_right rename_term];rewrite ArithmeticUniformRawReplacement.data_limit_rename,
 ArithmeticPolynomialEnvironmentBounds.worker_rename;unfold ArithmeticHereditaryProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma seed_sub b f:subst_term f (seed b)=seed (subst_term f b).
Proof. unfold seed,ArithmeticFusedZeroSelection.sum;cbn [fold_right subst_term];rewrite ArithmeticUniformRawReplacement.data_limit_subst,
 ArithmeticPolynomialEnvironmentBounds.worker_subst;unfold ArithmeticHereditaryProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma cost_ren b f:rename_term f (cost b)=cost (rename_term f b).
Proof. unfold cost,ArithmeticFusedZeroSelection.sum;cbn [fold_right rename_term];rewrite
 ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit_rename,ArithmeticEnvironmentShiftRecovery.syntax_limit_rename,
 ArithmeticEnvironmentLookupShiftConstruction.limit_rename,ArithmeticPolynomialEnvironmentBounds.original_rename,
 ArithmeticPolynomialEnvironmentBounds.worker_rename,!seed_ren;reflexivity. Qed.
Lemma cost_sub b f:subst_term f (cost b)=cost (subst_term f b).
Proof. unfold cost,ArithmeticFusedZeroSelection.sum;cbn [fold_right subst_term];rewrite
 ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit_subst,ArithmeticEnvironmentShiftRecovery.syntax_limit_subst,
 ArithmeticEnvironmentLookupShiftConstruction.limit_subst,ArithmeticPolynomialEnvironmentBounds.original_subst,
 ArithmeticPolynomialEnvironmentBounds.worker_subst,!seed_sub;reflexivity. Qed.
End ArithmeticFusedClosureShiftPrice.
