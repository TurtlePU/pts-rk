(** Closed EA interfaces for actual beta scope, bounded roots, and reset. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticQuantifierBlocks ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentCodeClosed ArithmeticVariableListBounds
 ArithmeticSingleEnvironmentBounds ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticPushScopeRecovery
 ArithmeticIdentityLogarithmicBounds ArithmeticBetaSourceDepth ArithmeticBoundedBetaRoot
 ArithmeticBetaRootResources ArithmeticBetaRootState.
Module ArithmeticBetaRootClosed.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentCodeClosed.ArithmeticIteratedEnvironmentCodeClosed.
Definition source_scope_sentence:=alls 11 (Imp (ArithmeticCheckerFacts.model (Var 10) (Var 9) (Succ (Var 10))) (Imp (ArithmeticHereditaryFacts.model (Var 8) (Var 9) (Succ (Var 10)) (Var 7) (Succ (Var 8))) (Imp (ArithmeticCheckerFacts.model (Var 6) (Var 5) (Succ (Var 6))) (Imp (ArithmeticHereditaryFacts.model (Var 4) (Var 5) (Succ (Var 6)) (Var 3) (Succ (Var 4))) (Imp (Le (ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit (Var 4)) (Var 6)) (Imp (Le (query EnvScope [Var 2;Succ (Var 2);Var 0]) (Var 4)) (Imp (ArithmeticCheckerFacts.fact (Var 9) (Succ (Var 10)) Scope [Var 2;Var 1]) (Imp (ArithmeticHereditaryFacts.fact (Var 7) (Succ (Var 8)) Push [Zero;Var 2;Var 1;Var 0]) (ArithmeticPushScopeRecovery.result (Var 4) (Var 3) (Var 2) (Var 0)))))))))).
Definition source_scope : derives [] source_scope_sentence.
Proof. unfold source_scope_sentence;do 11 apply all_intro;do 8 apply imp_intro;eapply ArithmeticPushScopeRecovery.recover;
 [do 7 apply under;apply here|do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.
Definition identity_bound_sentence:=alls 2 (Imp (Le (Exp (Var 1)) (Var 0)) (Le (ArithmeticVariableListBounds.limit (Var 1)) (Exp (ArithmeticIdentityLogarithmicBounds.logarithm (Var 0))))).
Definition identity_bound : derives [] identity_bound_sentence.
Proof. unfold identity_bound_sentence;do 2 apply all_intro;do 1 apply imp_intro;eapply ArithmeticIdentityLogarithmicBounds.capacity;
 [apply here]. Defined.
Definition small_root_sentence:=alls 8 (Imp (ArithmeticCheckerFacts.model (Var 7) (Var 6) (Succ (Var 7))) (Imp (ArithmeticHereditaryFacts.model (Var 5) (Var 6) (Succ (Var 7)) (Var 4) (Succ (Var 5))) (Imp (Le (Exp (ArithmeticIdentityLogarithmicBounds.logarithm (Var 1))) (Var 7)) (Imp (Le (ArithmeticSingleEnvironmentBounds.limit (ArithmeticBetaRootResources.data (Var 1) (Var 0))) (Var 5)) (Imp (Le (Exp (Var 3)) (Var 1)) (Imp (Le (Var 2) (Var 0)) (Imp (ArithmeticCheckerFacts.fact (Var 6) (Succ (Var 7)) Scope [Var 3;Var 2]) (ArithmeticBoundedBetaRoot.certificate (ArithmeticBetaRootResources.data (Var 1) (Var 0)) (Var 5) (Var 4) (Var 3) (Var 2))))))))).
Definition small_root : derives [] small_root_sentence.
Proof. unfold small_root_sentence;do 8 apply all_intro;do 7 apply imp_intro;eapply ArithmeticBoundedBetaRoot.small;
 [do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.
Definition reset_sentence:=alls 27 (let P:=parameters_at 10 in
 Imp (conditions P) (Imp (ArithmeticCheckerFacts.model (Var 7) (Var 6) (Succ (Var 7))) (Imp (ArithmeticHereditaryFacts.model (Var 5) (Var 6) (Succ (Var 7)) (Var 4) (Succ (Var 5))) (Imp (Le (Var 7) (base_bound P)) (Imp (Le (Var 5) (source_bound P)) (Imp (Le (Exp (ArithmeticIdentityLogarithmicBounds.logarithm (Var 1))) (Var 7)) (Imp (Le (ArithmeticSingleEnvironmentBounds.limit (ArithmeticBetaRootResources.data (Var 1) (Var 0))) (Var 5)) (Imp (Le (Exp (Var 3)) (Var 1)) (Imp (Le (Var 2) (Var 0)) (Imp (ArithmeticCheckerFacts.fact (Var 6) (Succ (Var 7)) Scope [Var 3;Var 2]) (Imp (envelope (Var 9) (Var 0)) (ArithmeticBetaRootState.certificate P (Var 9) (Var 8) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))))))))))))).
Definition reset : derives [] reset_sentence.
Proof. unfold reset_sentence;do 27 apply all_intro;do 11 apply imp_intro;eapply ArithmeticBetaRootState.construct;
 [do 10 apply under;apply here|do 9 apply under;apply here|do 8 apply under;apply here|do 7 apply under;apply here|do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.
Definition resource_sentence:=alls 3 (Imp (envelope (Var 2) (Var 0)) (Le (ArithmeticSingleEnvironmentBounds.limit (ArithmeticBetaRootResources.data (Var 1) (Var 0))) (Exp (level 9 (ArithmeticBetaRootResources.exponent (Var 2) (Var 1)))))).
Definition resource : derives [] resource_sentence.
Proof. unfold resource_sentence;do 3 apply all_intro;do 1 apply imp_intro;eapply ArithmeticBetaRootResources.worker_bound;
 [apply here]. Defined.
End ArithmeticBetaRootClosed.
Print Assumptions ArithmeticBetaRootClosed.source_scope.
Print Assumptions ArithmeticBetaRootClosed.identity_bound.
Print Assumptions ArithmeticBetaRootClosed.small_root.
Print Assumptions ArithmeticBetaRootClosed.reset.
Print Assumptions ArithmeticBetaRootClosed.resource.
