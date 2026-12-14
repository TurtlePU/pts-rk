(** The remembered source induction has one remaining structural callback. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTypingRowDescent ArithmeticFusedSourceRange ArithmeticFusedZeroFrameWitnesses ArithmeticFusedIndexedProductBranch ArithmeticFusedFramedLambdaBranch StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticTypedFamilyInvariant ArithmeticTypedFamilyClosure ArithmeticTypedEnvironmentSyntax ArithmeticFusedStagedSource ArithmeticFusedStagedDispatch
 ArithmeticFusedSourceRange ArithmeticFusedFramedRows ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedRowsFamily ArithmeticFusedFramedSetup
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroStructuralClauses ArithmeticFusedIndexedProductClause.
Module ArithmeticFusedFramedObligations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation schema:=ArithmeticFusedFramedRowsFamily.schema. Local Abbreviation rn:=rename_term.
Local Abbreviation info PF F0 p e d:=(ArithmeticFusedFramedRowsFamily.Family (ArithmeticFusedFramedRows.R.F.origin PF) (F0,p) e d).
Definition application G PF F0 p M cash:=forall j T0 L x e d, let O:=ArithmeticFusedFramedRows.R.F.origin PF in
ArithmeticFusedFramedRowsDispatch.ready G PF (F0,p) -> ArithmeticFusedFramedSetup.ready G F0 p -> derives G (ArithmeticFusedFramedRows.R.S.rows ArithmeticFusedFramedRowsFamily.observation false PF (F0,p) M cash j) ->
 derives G (ArithmeticTypingRowDescent.state O j T0 L) -> derives G (Le T0 (ArithmeticTypingRowDescent.pool_limit O)) -> derives G (Le L (ArithmeticTypingRowDescent.pool_limit O)) ->
 derives G (Le (ArithmeticFusedSourceRange.reserve e M (Succ j)) cash) -> derives G (Le (Add d (Succ j)) (ArithmeticTypingRowDescent.carrier O)) ->
 derives G (ArithmeticTypedFamilyClosure.actual schema (info PF F0 p e d) x) ->
 ArithmeticRelativeHornCases.branch typing_application G (normal_bound O) (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x
 (inst x (ArithmeticFusedFramedRows.R.I.property schema (info PF F0 p e d))).
Definition assemble G PF F0 p e (setup:ArithmeticFusedFramedSetup.ready G F0 p)
 (app:forall J f, ArithmeticFusedZeroFrameWitnesses.move G J f->
   application J (ArithmeticFusedFramedRows.R.F.ren f PF) (ArithmeticFusedFramedRows.F.rename_family f F0) (ArithmeticFusedFramedRows.R.map (rn f) p) Zero (rn f (ArithmeticFusedFramedRows.R.budget (ArithmeticFusedFramedRows.R.F.origin PF) e))):
 ArithmeticFusedFramedRowsDispatch.critical G PF (F0,p) e.
Proof.
 intros J f mv j T0 L x e0 d r height ih bt bl st fit literal span depth actual.
 pose proof (ArithmeticFusedFramedSetup.carry G J f F0 p mv setup) as setup0.
 split;[exact (ArithmeticFusedIndexedProductBranch.branch J (ArithmeticFusedFramedRows.R.F.ren f PF) _ _ Zero _ j T0 L x e0 d r setup0 ih st bt bl span depth actual)|].
 split;[exact (ArithmeticFusedFramedLambdaBranch.branch J (ArithmeticFusedFramedRows.R.F.ren f PF) _ _ Zero _ j T0 L x e0 d r setup0 ih st bt bl span depth actual)|].
 split;[eapply (app J f mv);first [exact r|eassumption]|exact tt].
Defined.
End ArithmeticFusedFramedObligations.
Print Assumptions ArithmeticFusedFramedObligations.assemble.
