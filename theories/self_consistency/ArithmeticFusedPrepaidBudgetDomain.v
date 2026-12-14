(** Recover the typing of the named product domain from the independently
    selected strict domain row, without naming its computed sort output. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedBinderAssembly ArithmeticFusedMemoryResult
 ArithmeticFusedFutureWorldEnvironment ArithmeticWorkerConstructionSetup ArithmeticHereditaryFunctionality ArithmeticTypingOffsetParameters
 ArithmeticFusedFutureGuardedWorld ArithmeticFactTransport ArithmeticArgumentPruning.
Module ArithmeticFusedPrepaidBudgetDomain.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module M:=ArithmeticFusedMemoryResult.ArithmeticFusedMemoryResult.
Module E:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module A:=ArithmeticFusedBinderAssembly.ArithmeticFusedBinderAssembly.
Local Abbreviation sort:=(ArithmeticCheckerProgram.unary StructuralCodes.TSort).
Local Abbreviation K L:=(ArithmeticWorkerConstructionSetup.source (E.construction L)).
Local Abbreviation rr L t x:=(replaced (K L) (Succ Zero) (E.depth L) (E.env L) t x).
Definition point G O P tick L Q seed g Dom a x V X
 (m:derives G (conditions (E.target L))) (mK:derives G (conditions (K L))) (given:derives G (rr L Dom X))
 (capture:derives G (M.point O P tick L Q seed g Dom (sort a) x V)):
 derives G (typing (E.target L) (E.depth L) (E.context L) X (sort a)).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ capture)) as joined.
 pose proof (A.at_sort G (E.source L) (E.target L) (Succ Zero) (E.arity L) (E.domain L) (E.depth L) (E.context L)
 (E.env L) Dom a x V m (and_left _ _ _ joined)) as typed.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique G (A.worker (K L)) (Succ Zero) (E.depth L) (E.env L) Dom x X
  (A.functional G (K L) mK) (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ joined))) given) as eq.
 eapply ArithmeticFactTransport.transport;[|exact typed].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact eq|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition sorted G O P tick L Q cap seed g Dom a X
 (m:derives G (conditions (E.target L))) (mK:derives G (conditions (K L))) (given:derives G (rr L Dom X))
 (result:derives G (M.result O P tick L Q cap seed g Dom (sort a))):
 derives G (typing (E.target L) (E.depth L) (E.context L) X (sort a)).
Proof.
 pose proof (push 2 cap G _ m) as mm;pose proof (push 2 cap G _ mK) as mk;unfold raise in mm,mk;rewrite conditions_rename in mm,mk.
 pose proof (push 2 cap G _ given) as rr0;unfold raise in rr0;rewrite replaced_rename in rr0.
 eapply M.eliminate;[|exact result]. unfold raise;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename.
 eapply (point _ (up_parameters 2 O) (ArithmeticTypingOffsetParameters.up_parameters 2 P) (up 2 tick) (E.lift 2 L)
  (ArithmeticFusedFutureGuardedWorld.up0 2 Q) (up 2 seed) (up 2 g) (up 2 Dom) (up 2 a) (Var 1) (Var 0)).
 - apply under;exact mm.
 - apply under;exact mk.
 - apply under;exact rr0.
 - unfold M.body,up;rewrite ArithmeticArgumentPruning.unary_rename;apply here.
Defined.
End ArithmeticFusedPrepaidBudgetDomain.
Print Assumptions ArithmeticFusedPrepaidBudgetDomain.sorted.
