(** Literal closed EA interfaces for polynomial environment construction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticQuantifierBlocks ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticPolynomialEnvironmentBounds ArithmeticPolynomialEnvironmentSyntax ArithmeticPolynomialEnvironmentTotality
 ArithmeticFixedPolynomialEnvironmentShift.
Module ArithmeticPolynomialEnvironmentClosed.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticPolynomialEnvironmentSyntax.ArithmeticPolynomialEnvironmentSyntax.
Definition totality_sentence:=ArithmeticQuantifierBlocks.alls 11
 (Imp (model (Var 10) (Var 8) (Succ (Var 10)))
 (Imp (model (Var 7) (Var 6) (Succ (Var 7)))
 (Imp (ArithmeticHereditaryFacts.model (Var 9) (Var 8) (Succ (Var 10)) (Var 5) (Succ (Var 9)))
 (Imp (ArithmeticHereditaryFacts.model (Var 4) (Var 6) (Succ (Var 7)) (Var 3) (Succ (Var 4)))
 (Imp (Le (ArithmeticPolynomialEnvironmentBounds.original (Var 9)) (Var 7))
 (Imp (Le (ArithmeticPolynomialEnvironmentBounds.worker (Var 9)) (Var 4))
 (Imp (fact (Var 5) (Succ (Var 9)) (slot EnvScope) [Var 2;Var 1;Var 0])
 (certificate (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))))))))).
Definition totality : derives [] totality_sentence.
Proof. unfold totality_sentence;do 11 apply all_intro;do 7 apply imp_intro;
 eapply ArithmeticPolynomialEnvironmentTotality.shift_total;
 [do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|
 do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Defined.
Definition fixed_sentence:=ArithmeticQuantifierBlocks.alls 7
 (Imp (model (Var 6) (Var 5) (Succ (Var 6)))
 (Imp (ArithmeticHereditaryFacts.model (Var 4) (Var 5) (Succ (Var 6)) (Var 3) (Succ (Var 4)))
 (Imp (Le (ArithmeticFixedPolynomialEnvironmentShift.original_capacity (Var 2) (Var 1) (Var 0)) (Var 6))
 (Imp (Le (ArithmeticFixedPolynomialEnvironmentShift.worker_capacity (Var 2) (Var 1) (Var 0)) (Var 4))
 (Imp (fact (Var 3) (Succ (Var 4)) (slot EnvScope) [Var 2;Var 1;Var 0])
 (certificate (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))))))).
Definition fixed : derives [] fixed_sentence.
Proof. unfold fixed_sentence;do 7 apply all_intro;do 5 apply imp_intro;
 eapply ArithmeticFixedPolynomialEnvironmentShift.construct;
 [do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Defined.
End ArithmeticPolynomialEnvironmentClosed.
Print Assumptions ArithmeticPolynomialEnvironmentClosed.totality.
Print Assumptions ArithmeticPolynomialEnvironmentClosed.fixed.
