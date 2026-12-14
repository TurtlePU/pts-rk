(** Recover original source-head facts before proving constructive closure. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticFiniteComprehension ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.
Module ArithmeticWorkerConstructionSource.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax.
Definition syntax_bound P:=ArithmeticHereditaryNormalSetup.syntax_bound (source P).
Definition syntax_table P:=ArithmeticHereditaryNormalSetup.syntax_table (source P).
Definition worker_model G P (HM:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))).
Proof. exact (ArithmeticHereditaryNormalSetup.worker_model G (source P) (source_conditions G P HM)). Defined.
Definition original_model G P (HM:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))).
Proof. exact (ArithmeticHereditaryNormalSetup.original_model G (source P) (source_conditions G P HM)). Defined.
Definition source_head G P x op xs (HE:derives G (Eq (query op xs) x))
 (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
 (HO:derives G (member (worker_table P) x)) : derives G (fact (worker_table P) (Succ (worker_bound P)) (slot op) xs).
Proof. apply and_intro.
 - eapply left_equality;[apply successor;apply symmetry;exact HE|exact HB].
 - eapply ArithmeticCallCongruence.member_equal;[apply symmetry;exact HE|exact HO].
Defined.
End ArithmeticWorkerConstructionSource.
Print Assumptions ArithmeticWorkerConstructionSource.source_head.
