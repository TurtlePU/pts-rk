(** A closed EA deduction of the joint worker construction property.
    Its model and numerical guards remain explicit;
    this is transport of source computations, not source totality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticQuantifierBlocks ArithmeticFiniteRelationInduction ArithmeticRememberedInvariant ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSetup ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax ArithmeticBoundedWorker.
Module ArithmeticBoundedWorkerDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedWorkerSetup.ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax.ArithmeticBoundedWorkerSyntax.
Definition parameters_at:=BoundedWorkerParameters
 (ArithmeticHereditaryNormalSetup.HereditaryNormalParameters (Var 39) (Var 38) (Var 37) (Var 36) (Var 35) (Var 34) (Var 33) (Var 32))
 (ArithmeticHereditaryNaturalitySetup.HereditaryNaturalityParameters (Var 31) (Var 30) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22))
 (ArithmeticIteratedEnvironmentSetup.IteratedEnvironmentParameters (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5))
 (Var 4) (Var 3) (Var 2) (Var 1) (Var 0).
Definition sentence:=alls 40 (Imp (conditions parameters_at)
 (ArithmeticFiniteRelationInduction.invariant
 (ArithmeticRememberedInvariant.remember (worker_table parameters_at) (property parameters_at))
 (worker_table parameters_at) (Succ (worker_bound parameters_at)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;repeat apply all_intro;apply imp_intro;apply ArithmeticBoundedWorker.all_properties,here. Defined.
End ArithmeticBoundedWorkerDeductions.
Print Assumptions ArithmeticBoundedWorkerDeductions.universal.
