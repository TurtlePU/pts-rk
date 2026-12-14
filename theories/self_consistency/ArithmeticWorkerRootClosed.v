(** Literal EA sentences for the source-indexed root invariant. Every
    model and numerical guard is explicit; worker outputs are conclusions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticQuantifierBlocks ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentCodeClosed
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticEnvironmentLiftBudget ArithmeticEnvironmentShiftRecovery
 ArithmeticSourceDepthExport ArithmeticWorkerRootBounds ArithmeticBetaRootResources ArithmeticIdentityLogarithmicBounds
 ArithmeticSingleEnvironmentBounds ArithmeticWorkerRootState ArithmeticWorkerRootStep ArithmeticWorkerRootReset ArithmeticWorkerRootFirst ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticWorkerRootClosed.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentCodeClosed.ArithmeticIteratedEnvironmentCodeClosed
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Import ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.
Definition state_bound_sentence:=alls 27 (let P:=parameters_at 10 in
 Imp (conditions P) (Imp (ArithmeticHereditaryFacts.model (Var 5) (Var 6) (Succ (Var 7)) (Var 4) (Succ (Var 5))) (Imp (Le (Var 9) (Exp (Var 0))) (Imp (ArithmeticWorkerRootState.state P (Var 9) (Var 8) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1)) (envelope (ArithmeticEnvironmentLiftBudget.polynomial (Var 8) (Add (Var 0) (Var 0))) (Var 1)))))).
Definition state_bound : derives [] state_bound_sentence.
Proof. unfold state_bound_sentence;do 27 apply all_intro;do 4 apply imp_intro;eapply ArithmeticWorkerRootState.envelope_bound;
 [do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.
Definition binder_sentence:=alls 28 (let P:=parameters_at 11 in
 Imp (conditions P) (Imp (ArithmeticCheckerFacts.model (Var 8) (Var 7) (Succ (Var 8))) (Imp (ArithmeticHereditaryFacts.model (Var 6) (Var 7) (Succ (Var 8)) (Var 5) (Succ (Var 6))) (Imp (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit (Var 6)) (Var 8)) (Imp (Le (Exp (level 4 (ArithmeticSourceDepthExport.budget (Var 9) (Var 4)))) (Var 6)) (Imp (Le (Succ (Succ (Var 10))) (base_bound P)) (Imp (Le (ArithmeticWorkerRootBounds.source_original (Var 10)) (Var 8)) (Imp (Le (ArithmeticWorkerRootBounds.source_worker (Var 10)) (Var 6)) (Imp (Le (invoke Natural [Zero;Zero]) (Var 8)) (Imp (Le (ArithmeticWorkerRootBounds.variable_head (Var 10)) (Var 8)) (Imp (Le (ArithmeticWorkerRootBounds.scope_head (Var 10)) (Var 6)) (Imp (Le (Var 10) (Exp (Var 4))) (Imp (Le (lifted (Var 0)) (Var 10)) (Imp (ArithmeticHereditaryFacts.fact (Var 5) (Succ (Var 6)) EnvShift [(Var 2);(Var 0)]) (Imp (Le (Var 3) (Var 10)) (Imp (ArithmeticWorkerRootState.state P (Var 10) (Var 9) (Var 6) (Var 5) (Var 3) (Var 2) (Var 1)) (ArithmeticWorkerRootStep.step P (Var 10) (Var 9) (Var 6) (Var 5) (Var 3) (Var 2) (Var 1) (Var 0)))))))))))))))))).
Definition binder : derives [] binder_sentence.
Proof. unfold binder_sentence;do 28 apply all_intro;do 16 apply imp_intro;eapply ArithmeticWorkerRootStep.construct;
 [do 15 apply under;apply here|do 14 apply under;apply here|do 13 apply under;apply here|do 12 apply under;apply here|do 11 apply under;apply here|do 10 apply under;apply here|do 9 apply under;apply here|do 8 apply under;apply here|do 7 apply under;apply here|do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.
Definition reset_sentence:=alls 28 (let P:=parameters_at 11 in
 Imp (conditions P) (Imp (ArithmeticCheckerFacts.model (Var 8) (Var 7) (Succ (Var 8))) (Imp (ArithmeticHereditaryFacts.model (Var 6) (Var 7) (Succ (Var 8)) (Var 5) (Succ (Var 6))) (Imp (Le (Var 8) (base_bound P)) (Imp (Le (Var 6) (source_bound P)) (Imp (Le (Exp (ArithmeticIdentityLogarithmicBounds.logarithm (Var 1))) (Var 8)) (Imp (Le (ArithmeticSingleEnvironmentBounds.limit (ArithmeticBetaRootResources.data (Var 1) (Var 0))) (Var 6)) (Imp (Le (Var 3) (Var 10)) (Imp (Le (Var 10) (Exp (Var 1))) (Imp (ArithmeticHereditaryFacts.fact (Var 5) (Succ (Var 6)) EnvScope [(Var 4);Succ (Var 4);(Var 3)]) (Imp (Le (Var 2) (Var 0)) (Imp (ArithmeticCheckerFacts.fact (Var 7) (Succ (Var 8)) Scope [Succ (Var 4);(Var 2)]) (Imp (envelope (Var 9) (Var 0)) (ArithmeticWorkerRootReset.certificate P (Var 10) (Var 9) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1))))))))))))))).
Definition reset : derives [] reset_sentence.
Proof. unfold reset_sentence;do 28 apply all_intro;do 13 apply imp_intro;eapply ArithmeticWorkerRootReset.construct;
 [do 12 apply under;apply here|do 11 apply under;apply here|do 10 apply under;apply here|do 9 apply under;apply here|do 8 apply under;apply here|do 7 apply under;apply here|do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.
Definition first_sentence:=alls 26 (let P:=parameters_at 9 in
 Imp (conditions P) (Imp (ArithmeticCheckerFacts.model (Var 6) (Var 5) (Succ (Var 6))) (Imp (ArithmeticHereditaryFacts.model (Var 4) (Var 5) (Succ (Var 6)) (Var 3) (Succ (Var 4))) (Imp (Le (Var 6) (base_bound P)) (Imp (Le (Var 4) (source_bound P)) (Imp (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit (Var 4)) (Var 6)) (Imp (Le (Exp (level 4 (Var 7))) (Var 4)) (Imp (Le (Succ Zero) (base_bound P)) (Imp (Le (Var 0) (Var 8)) (Imp (ArithmeticHereditaryFacts.fact (Var 3) (Succ (Var 4)) EnvScope [(Var 2);(Var 1);(Var 0)]) (Imp (envelope (Var 7) (Var 0)) (Imp (Le (numeral 5) (Var 7)) (ArithmeticWorkerRootFirst.certificate P (Var 8) (Var 7) (Var 4) (Var 3) (Var 2) (Var 0)))))))))))))).
Definition first : derives [] first_sentence.
Proof. unfold first_sentence;do 26 apply all_intro;do 12 apply imp_intro;eapply ArithmeticWorkerRootFirst.construct;
 [do 11 apply under;apply here|do 10 apply under;apply here|do 9 apply under;apply here|do 8 apply under;apply here|do 7 apply under;apply here|do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.
End ArithmeticWorkerRootClosed.
Print Assumptions ArithmeticWorkerRootClosed.state_bound.
Print Assumptions ArithmeticWorkerRootClosed.binder.
Print Assumptions ArithmeticWorkerRootClosed.reset.
Print Assumptions ArithmeticWorkerRootClosed.first.
