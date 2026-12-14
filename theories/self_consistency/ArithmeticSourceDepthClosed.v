(** Literal universally quantified EA interfaces. All model and numerical
    premises are visible; destination shift certificates are conclusions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticQuantifierBlocks ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentCodeClosed
 ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticFixedPolynomialEnvironmentShift ArithmeticSourceDepthState ArithmeticSourceDepthExport
 ArithmeticEnvironmentShiftRecovery ArithmeticPolynomialEnvironmentPreservation.
Module ArithmeticSourceDepthClosed.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax
 ArithmeticIteratedEnvironmentCodeClosed.ArithmeticIteratedEnvironmentCodeClosed ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition next_sentence:=alls 25 (let P:=parameters_at 8 in
 Imp (conditions P) (Imp (ArithmeticCheckerFacts.model (Var 5) (Var 4) (Succ (Var 5))) (Imp (ArithmeticHereditaryFacts.model (Var 3) (Var 4) (Succ (Var 5)) (Var 2) (Succ (Var 3))) (Imp (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit (Var 3)) (Var 5)) (Imp (Le (Exp (level 4 (ArithmeticSourceDepthExport.budget (Var 7) (Var 1)))) (Var 3)) (Imp (Le (Succ (Succ (Var 6))) (base_bound P)) (Imp (ArithmeticSourceDepthState.state P (Var 7) (Var 6) (Var 0)) (Imp (Le (Exp (Var 6)) (Var 1)) (ArithmeticSourceDepthExport.certificate P (Var 7) (Succ (Var 6)) (Var 3) (Var 2) (Var 0)))))))))).
Definition next : derives [] next_sentence.
Proof. unfold next_sentence;do 25 apply all_intro;do 8 apply imp_intro;eapply ArithmeticSourceDepthExport.next;
 [do 7 apply under;apply here|do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.
Definition first_sentence:=alls 26 (let P:=parameters_at 9 in
 Imp (conditions P) (Imp (ArithmeticCheckerFacts.model (Var 6) (Var 5) (Succ (Var 6))) (Imp (ArithmeticHereditaryFacts.model (Var 4) (Var 5) (Succ (Var 6)) (Var 3) (Succ (Var 4))) (Imp (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit (Var 4)) (Var 6)) (Imp (Le (Exp (level 4 (Var 8))) (Var 4)) (Imp (Le (Succ Zero) (base_bound P)) (Imp (source_scoped P (Var 2) (Var 1) (Var 0)) (Imp (envelope (Var 8) (Var 0)) (Imp (Le (numeral 5) (Var 8)) (ArithmeticSourceDepthExport.certificate P (Var 8) (Var 7) (Var 4) (Var 3) (Var 0))))))))))).
Definition first : derives [] first_sentence.
Proof. unfold first_sentence;do 26 apply all_intro;do 9 apply imp_intro;eapply ArithmeticSourceDepthExport.first;
 [do 8 apply under;apply here|do 7 apply under;apply here|do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.
Definition state_bound_sentence:=alls 21 (let P:=parameters_at 4 in
 Imp (conditions P) (Imp (ArithmeticSourceDepthState.state P (Var 3) (Var 2) (Var 1)) (Imp (Le (Exp (Var 2)) (Var 0)) (envelope (ArithmeticSourceDepthExport.budget (Var 3) (Var 0)) (Var 1))))).
Definition state_bound : derives [] state_bound_sentence.
Proof. unfold state_bound_sentence;do 21 apply all_intro;do 3 apply imp_intro;eapply ArithmeticSourceDepthExport.state_envelope;
 [do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.
Definition recovery_sentence:=alls 10 (Imp (ArithmeticCheckerFacts.model (Var 9) (Var 8) (Succ (Var 9))) (Imp (ArithmeticHereditaryFacts.model (Var 7) (Var 8) (Succ (Var 9)) (Var 6) (Succ (Var 7))) (Imp (ArithmeticCheckerFacts.model (Var 5) (Var 4) (Succ (Var 5))) (Imp (ArithmeticHereditaryFacts.model (Var 3) (Var 4) (Succ (Var 5)) (Var 2) (Succ (Var 3))) (Imp (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit (Var 3)) (Var 5)) (Imp (ArithmeticEnvironmentShiftRecovery.shifted (Var 6) (Var 7) (Var 1) (Var 0)) (Imp (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [Var 1;Var 0]) (Var 3)) (ArithmeticEnvironmentShiftRecovery.shifted (Var 2) (Var 3) (Var 1) (Var 0))))))))).
Definition recovery : derives [] recovery_sentence.
Proof. unfold recovery_sentence;do 10 apply all_intro;do 7 apply imp_intro;eapply ArithmeticEnvironmentShiftRecovery.recover;
 [do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.
Definition scope_sentence:=alls 8 (Imp (ArithmeticCheckerFacts.model (Var 7) (Var 6) (Succ (Var 7))) (Imp (ArithmeticHereditaryFacts.model (Var 5) (Var 6) (Succ (Var 7)) (Var 4) (Succ (Var 5))) (Imp (Le (ArithmeticFixedPolynomialEnvironmentShift.original_capacity (Var 3) (Var 2) (Var 1)) (Var 7)) (Imp (Le (ArithmeticFixedPolynomialEnvironmentShift.worker_capacity (Var 3) (Var 2) (Var 1)) (Var 5)) (Imp (ArithmeticHereditaryFacts.fact (Var 4) (Succ (Var 5)) ArithmeticHereditaryProgram.EnvScope [Var 3;Var 2;Var 1]) (Imp (ArithmeticHereditaryFacts.fact (Var 4) (Succ (Var 5)) ArithmeticHereditaryProgram.EnvShift [Var 1;Var 0]) (ArithmeticHereditaryFacts.fact (Var 4) (Succ (Var 5)) ArithmeticHereditaryProgram.EnvScope [Succ (Var 3);Var 2;Var 0]))))))).
Definition scope : derives [] scope_sentence.
Proof. unfold scope_sentence;do 8 apply all_intro;do 6 apply imp_intro;eapply ArithmeticPolynomialEnvironmentPreservation.shifted_scope;
 [do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.
End ArithmeticSourceDepthClosed.
Print Assumptions ArithmeticSourceDepthClosed.next.
Print Assumptions ArithmeticSourceDepthClosed.first.
Print Assumptions ArithmeticSourceDepthClosed.state_bound.
Print Assumptions ArithmeticSourceDepthClosed.recovery.
Print Assumptions ArithmeticSourceDepthClosed.scope.
