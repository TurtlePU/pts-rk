(** Principal deletion on all six typing constructors, at its actual classifier cut. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptPricedDeletion Require Ledger.
From ManuscriptRetainedRoot Require Cuts.
From ManuscriptConversionWalk Require Walk.
From ManuscriptConversionRoot Require Allocate.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition use:=Allocate.use.

Theorem from_link G W R V H L K CW CR PW PH degree annotation a d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (pass:derives G(DegreeProgram.table PW CW CR PH))(link:derives G(Cuts.hit PW PH degree annotation a))
 (paid:Ledger.inputs G a d h)(go:use G a d h Z):derives G Z.
Proof.
 exact(Allocate.from_link Walk.at_conversion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   source body operand raw pass link paid go).
Qed.
Print Assumptions from_link.
