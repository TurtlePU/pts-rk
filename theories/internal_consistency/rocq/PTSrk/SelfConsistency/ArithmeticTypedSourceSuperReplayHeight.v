(** The fixed elementary replay carrier fits below a 299-row allowance.
    Evaluating the small component heights avoids expanding its full tree. *)
From Stdlib Require Import Lia Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticTreeCodes ArithmeticParallelPassBounds ArithmeticParallelPassBudget ArithmeticParallelPassExistence ArithmeticParallelPassModels ArithmeticNumericEnvelopes
 ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneOrigin ArithmeticWorkerBodyParallelProgram ArithmeticScopePolynomialRecovery ArithmeticScopeCarrier ArithmeticSuperdevelopmentSubstitutionHeight
 ArithmeticContextInsertionSyntax ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFormulaActions ArithmeticExponentLaws
 ArithmeticTypedSourceSuperReplaySupply ArithmeticSuperdevelopment.
Module ArithmeticTypedSourceSuperReplayHeight.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Opaque iterate.
Definition output G w:derives G (Le (code w) (iterate 24 w)).
Proof. rewrite <-ArithmeticWorkerBodyRankOneOrigin.price_height;apply ArithmeticWorkerBodyRankOneResult.tower_bound. Defined.
Definition start G w:derives G (Le (input w) (iterate 26 w)).
Proof. unfold input;rewrite (iterate_add 2 24);apply sum_bound;[eapply transitive;[apply ArithmeticExponentLaws.lower|apply (height_monotone 1 24);lia]|apply output]. Defined.
Definition compact G w:derives G (Le (small w) (iterate 136 w)).
Proof. unfold small;rewrite (iterate_add 56 80),(iterate_add 54 26).
 eapply transitive;[|apply monotone;eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.scope|apply monotone,start]].
 pose proof (expression_bound (ArithmeticScopePolynomialRecovery.capacity (Var 0)) G (fun _=>ArithmeticScopeCarrier.scope_limit (input w)) _ (fun _=>reflexive _ _)) as H.
 rewrite ArithmeticScopePolynomialRecovery.capacity_subst in H.
 change (derives G (Le (ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit (input w))) (iterate 56 (ArithmeticScopeCarrier.scope_limit (input w))))) in H;exact H.
Defined.
Theorem syntax G w:derives G (Le (raw w) (iterate 232 w)).
Proof. unfold raw;rewrite (iterate_add 2 230);apply sum_bound;[eapply transitive;[apply compact|apply (height_monotone 136 230);lia]|
 rewrite (iterate_add 94 136);eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.raw|apply monotone,compact]]. Qed.
Definition app_code G w:derives G (Le (ArithmeticCheckerProgram.binary StructuralCodes.TApp (code w) (code w)) (iterate 69 w)).
Proof. rewrite (iterate_add 45 24);eapply transitive;[|apply monotone,output].
 pose proof (expression_bound (ArithmeticCheckerProgram.binary StructuralCodes.TApp (Var 0) (Var 0)) G (fun _=>code w) (code w) (fun _=>reflexive _ _)) as H;
 rewrite ArithmeticContextInsertionSyntax.binary_subst in H;exact H. Defined.
Definition body G w:derives G (Le (region w) (iterate 236 w)).
Proof. unfold region;rewrite (iterate_add 2 234);apply sum_bound;[eapply transitive;[apply start|apply (height_monotone 26 234);lia]|].
 rewrite (iterate_add 2 232);apply sum_bound;[apply syntax|eapply transitive;[apply app_code|apply (height_monotone 69 232);lia]]. Defined.
Theorem graph G w:derives G (Le (runs w) (iterate 299 w)).
Proof. unfold runs;rewrite (iterate_add 63 236);eapply transitive;[|apply monotone,body].
 pose proof (expression_bound (ArithmeticWorkerBodyParallelProgram.query (Var 0) (Var 0) (Var 0)) G (fun _=>region w) (region w) (fun _=>reflexive _ _)) as H.
 unfold ArithmeticWorkerBodyParallelProgram.query in H;rewrite ArithmeticCallSyntax.invoke_subst in H;exact H. Qed.
Theorem restrict G V C R Q W A S Z B F w n t u (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (M:derives G (ArithmeticSuperdevelopment.model V R (Succ C) Q)) (MS:derives G (ArithmeticCheckerFacts.model A S (Succ A)))
 (N:derives G (ArithmeticSuperdevelopment.model W S (Succ A) Z))
 (stage:derives G (Le (iterate 299 w) W)) (base:derives G (Le (iterate 232 w) A))
 (MB:derives G (ArithmeticCheckerFacts.model B F (Succ B))) (X:derives G (Le (Add n t) w)) (SC:derives G (ArithmeticCheckerFacts.fact F (Succ B) ArithmeticCheckerProgram.Scope [n;t]))
 (E:derives G (ArithmeticWorkerBodyParallelProgram.pass V Q n t u)):derives G (ArithmeticWorkerBodyParallelProgram.pass W Z n t u).
Proof. eapply ArithmeticTypedSourceSuperReplaySupply.restrict;[exact MR|exact M|exact MS|exact N|eapply transitive;[apply graph|exact stage]|
 eapply transitive;[apply syntax|exact base]|exact MB|exact X|exact SC|exact E]. Qed.
End ArithmeticTypedSourceSuperReplayHeight.
Print Assumptions ArithmeticTypedSourceSuperReplayHeight.restrict.
