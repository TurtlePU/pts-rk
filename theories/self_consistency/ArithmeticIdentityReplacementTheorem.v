(** Closed EA identity-replacement totality. Original syntax and normality
    remain the input certificates; all hereditary models and outputs are built. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax
  ArithmeticVariableListBounds ArithmeticIdentityReplacementPackage ArithmeticIdentityReplacementModels.
Module ArithmeticIdentityReplacementTheorem.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticVariableListBounds.ArithmeticVariableListBounds.
Definition premises q V R N r n t:=And (ArithmeticCheckerFacts.model (limit V) R (Succ (limit V)))
  (And (ArithmeticNormalizedFacts.model V R (Succ (limit V)) N (Succ V))
    (And (Le r (limit V)) (ArithmeticCheckerFacts.fact N (Succ V)
      (ArithmeticNormalizedProgram.slot (ArithmeticReadbackImageSyntax.normal_op q)) [n;t]))).
Definition claim q V R N r n t:=Imp (premises q V R N r n t)
  (ArithmeticIdentityReplacementPackage.package (limit V) (limit (limit V)) R r n t).
Definition deduction G q V R N r n t : derives G (claim q V R N r n t).
Proof.
  apply imp_intro;eapply ArithmeticIdentityReplacementModels.construct.
  - eapply and_left;apply here.
  - eapply and_left;eapply and_right;apply here.
  - apply reflexive.
  - apply reflexive.
  - eapply and_left;eapply and_right;eapply and_right;apply here.
  - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
Definition universal q : derives [] (All (All (All (All (All (All (claim q (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))))))).
Proof. do 6 (apply all_intro);apply deduction. Defined.
End ArithmeticIdentityReplacementTheorem.
Print Assumptions ArithmeticIdentityReplacementTheorem.universal.
