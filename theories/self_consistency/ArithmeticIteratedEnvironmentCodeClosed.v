(** Literal universal EA deductions bounding existing iterated representations.
    The representation itself is supplied; its code bound is derived. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticQuantifierBlocks ArithmeticPairEnvelope
 ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticEnvironmentLiftBudget
 ArithmeticIteratedEnvironmentCode.
Module ArithmeticIteratedEnvironmentCodeClosed.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax
 ArithmeticEnvironmentLiftBudget.ArithmeticEnvironmentLiftBudget.
Definition parameters_at j:=IteratedEnvironmentParameters
 (Var (j+16)) (Var (j+15)) (Var (j+14)) (Var (j+13)) (Var (j+12)) (Var (j+11))
 (Var (j+10)) (Var (j+9)) (Var (j+8)) (Var (j+7)) (Var (j+6)) (Var (j+5))
 (Var (j+4)) (Var (j+3)) (Var (j+2)) (Var (j+1)) (Var j).
Definition sentence:=alls 23 (let P:=parameters_at 6 in
 Imp (conditions P) (Imp (source_scoped P (Var 3) (Var 2) (Var 1))
 (Imp (envelope (Var 5) (Var 1)) (Imp (Le (Var 4) (base_bound P))
 (Imp (represented P (Var 4) (Var 1) (Var 0)) (result (Var 5) (Var 4) (Var 0))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 23 apply all_intro;do 5 apply imp_intro;eapply ArithmeticIteratedEnvironmentCode.bound;
 [apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
Definition polynomial_sentence:=alls 24 (let P:=parameters_at 7 in
 Imp (conditions P) (Imp (source_scoped P (Var 4) (Var 3) (Var 2))
 (Imp (envelope (Var 6) (Var 2)) (Imp (Le (Var 5) (base_bound P))
 (Imp (represented P (Var 5) (Var 2) (Var 1)) (Imp (Le (Exp (Var 5)) (Var 0))
 (envelope (polynomial (Var 6) (Var 0)) (Var 1)))))))).
Definition polynomial_universal : derives [] polynomial_sentence.
Proof. unfold polynomial_sentence;do 24 apply all_intro;do 6 apply imp_intro;eapply ArithmeticIteratedEnvironmentCode.polynomial_bound;
 [apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|
 apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticIteratedEnvironmentCodeClosed.
Print Assumptions ArithmeticIteratedEnvironmentCodeClosed.universal.
Print Assumptions ArithmeticIteratedEnvironmentCodeClosed.polynomial_universal.
