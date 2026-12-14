(** Read the paid contraction inputs directly from the normalized application
    clause, including the two strictly earlier domain/codomain rows and the
    externally certified grades. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticRelativeHornActions ArithmeticRelativeHornArguments
 ArithmeticTypingRowDescent ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyInstance
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilyBinder ArithmeticFusedApplicationRange
 ArithmeticFusedMemoryHorizon ArithmeticFusedMemorySource ArithmeticFusedMemoryPremise ArithmeticFusedFutureSourceMemory
 ArithmeticFusedGradedFunding ArithmeticFusedGradedLookup ArithmeticFusedSourceRange ArithmeticWorkerConstructionSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedPrepaidBudgetInputs ArithmeticFusedPrepaidBudgetRule ArithmeticFusedPrepaidBudgetScale.
Module ArithmeticFusedPrepaidBudgetMatrix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module N:=ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation seed:=ArithmeticFusedGradedFunding.seed.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation rr s v t u:=(replaced (ArithmeticWorkerConstructionSetup.source (worker s)) (Succ Zero) (depth v) (env v) t u).
Section Matrix.
Context (G:list formula) (O:parameters) (physical:setup) (k0 n0 available w Z:term) (a:nat->term).
Let s:=move_setup (fun i=>15+i) physical.
Let v:=ArithmeticFusedFutureFamilyInstance.at_frame k0 n0 available a (Var 0) (Var 1).
Variables (g j tab L e head_code I0 fn X Y u:term).
Let step0:=ArithmeticFusedMemoryHorizon.step O.
Let h:=Add (W.stride O) e.
Let high:=W.absolute O (Succ g).
Local Abbreviation matrix:=ArithmeticRelativeHornActions.matrix.
Definition guards (literal:derives G (matrix N.typing_application (syntax_table (origin physical))
  (Succ (syntax_bound (origin physical))) L (R.carrier (origin physical)) head_code))
 (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z)
 (prev:derives G (W.rows false (ArithmeticFusedApplicationRange.family s v w Z)
  (ArithmeticFusedMemorySource.Retained (seed s) O) step0 (remaining v) j))
 (rows:derives G (R.state (origin s) j tab (up 15 L))) (bt:derives G (Le tab (R.pool_limit (origin s))))
 (bl:derives G (Le (up 15 L) (R.pool_limit (origin s))))
 (reach:derives G (Le (ArithmeticFusedSourceRange.reserve e step0 (Succ j)) (remaining v)))
 (grade:derives G (Le (Add g (Succ j)) (R.carrier (origin s))))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) (seed s) (W.absolute O g) (depth v) (context v)))
 (memory:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (normal_app:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (binary TApp (Var 2) (Var 3))))
 (index:derives G (Le I0 (ArithmeticFusedApplicationRange.capacity s)))
 (pair:derives G (ArithmeticFusedMemoryPremise.selected O s v h (seed s) high (Var 2) (pi (Var 4) (Var 5)) (Var 3) (Var 4) I0))
 (sf:derives G (rr s v (Var 2) fn)) (tf:derives G (rr s v (pi (Var 4) (Var 5)) (pi X Y)))
 (sa:derives G (rr s v (Var 3) u)) (tx:derives G (rr s v (Var 4) X)) (head:derives G (lambda fn)):
 derives G (ArithmeticFusedPrepaidBudgetInputs.inputs O s v h high (Var 2) (pi (Var 4) (Var 5)) (Var 3) (Var 4) I0 fn X Y u).
Proof.
 eapply (ArithmeticFusedPrepaidBudgetRule.guards G O s v w Z g j tab (up 15 L) e (Var 2) (Var 3) (Var 4) (Var 5) (Var 9) (Var 10) (Var 11) (Var 12));
 [exact ready|exact prev|exact rows|exact bt|exact bl| | | | | | |exact reach|exact grade|exact root|exact memory|exact normal_app|exact index|exact pair|exact sf|exact tf|exact sa|exact tx|exact head].
 - exact (ArithmeticFusedMemoryPremise.literal_function _ _ _ _ _ _ literal).
 - exact (ArithmeticFusedApplicationRange.literal_argument _ _ _ _ _ _ literal).
 - exact (ArithmeticRelativeHornArguments.recursive_premise G N.typing_application _ _ L _ head_code 3 (N.slot N.Typing)
   [Var 0;Var 1;Var 4;unary TSort (Var 9)] ltac:(cbn;lia) eq_refl literal).
 - exact (ArithmeticRelativeHornArguments.recursive_premise G N.typing_application _ _ L _ head_code 4 (N.slot N.Typing)
   [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 5;unary TSort (Var 11)] ltac:(cbn;lia) eq_refl literal).
 - exact (ArithmeticRelativeHornArguments.external_premise G N.typing_application _ _ L _ head_code 0 Natural [Var 9;Var 10] ltac:(cbn;lia) eq_refl literal).
 - exact (ArithmeticRelativeHornArguments.external_premise G N.typing_application _ _ L _ head_code 1 Natural [Var 11;Var 12] ltac:(cbn;lia) eq_refl literal).
Defined.
End Matrix.
End ArithmeticFusedPrepaidBudgetMatrix.
Print Assumptions ArithmeticFusedPrepaidBudgetMatrix.guards.
