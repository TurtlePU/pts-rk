(** Price the scope checker used by the one-step triangle, including an
    independently supplied raw-substitution carrier. The fixed scope term
    has syntactic tower height 112 in its two inputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticParallelPassBounds ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticSuperdevelopmentSubstitutionScope ArithmeticTypedSourceSuperReplayHeight.
Module ArithmeticTypedSourceLocalTriangleBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Abbreviation limit:=ArithmeticSuperdevelopmentSubstitutionScope.limit.
Lemma limit_subst V A s:subst_term s (limit V A)=limit (subst_term s V) (subst_term s A).
Proof. unfold limit,ArithmeticSuperdevelopmentSubstitutionScope.auxiliary;rewrite ArithmeticScopeCarrier.scope_limit_subst;cbn [subst_term];rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma cost:height (limit (Var 0) (Var 1))=112. Proof. vm_compute;reflexivity. Qed.
Local Opaque iterate.
Theorem scope G V A z (R:derives G (Le V z)) (S:derives G (Le A z)):derives G (Le (limit V A) (iterate 112 z)).
Proof. pose (s:=fun i=>match i with 0=>V|_=>A end);pose proof (expression_bound (limit (Var 0) (Var 1)) G s z (fun i=>match i as j return derives G (Le (s j) z) with 0=>R|Datatypes.S _=>S end)) as H;rewrite limit_subst,cost in H;exact H. Qed.
Theorem guards G w W A B (R:derives G (Le (iterate 232 w) A)) (U:derives G (Le A (iterate 299 w))) (C:derives G (Le (iterate 383 w) W)) (D:derives G (Le (iterate 411 w) B)):
 derives G (And (Le (raw w) A) (And (Le (iterate 383 w) W) (Le (limit (runs w) A) B))).
Proof.
 apply and_intro;[eapply transitive;[exact (ArithmeticTypedSourceSuperReplayHeight.syntax G w)|exact R]|apply and_intro;[exact C|]].
 eapply transitive;[exact (scope G (runs w) A (iterate 299 w) (ArithmeticTypedSourceSuperReplayHeight.graph G w) U)|].
 change (derives G (Le (iterate 112 (iterate 299 w)) B));rewrite <-iterate_add;exact D.
Qed.
End ArithmeticTypedSourceLocalTriangleBudget.
Print Assumptions ArithmeticTypedSourceLocalTriangleBudget.guards.
