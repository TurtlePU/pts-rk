(** The body instance of structural copy transport at the successor cutoff. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionRequest ArithmeticStampCopyStorage ArithmeticStampCopyResult ArithmeticStructuralCopyChildren.
Module ArithmeticRetainedLambdaChild.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation tag0:=(Binder true).
Local Abbreviation rq:=ArithmeticRankedSubstitutionRequest.request.
Local Abbreviation tables:=ArithmeticStampCopyStorage.tables.
Local Abbreviation out:=ArithmeticStampCopyResult.output.
Definition body G p s k j m x B u (P:derives G (model_at p))(C:tables G p)(S:rq G p tag0 s k j m x (lam B u)):
 derives G (out p (Succ k)(s 3)(s 5)(Succ m) u (s 7)(s 9)).
Proof. exact (and_right _ _ _ (ArithmeticStructuralCopyChildren.both G p true true s k j m x B u P C S)). Qed.
End ArithmeticRetainedLambdaChild.
Print Assumptions ArithmeticRetainedLambdaChild.body.
