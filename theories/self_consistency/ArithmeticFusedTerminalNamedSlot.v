(** Re-evaluating a source argument in the same compact worker and
    environment gives validity for the two already stored values. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticHereditaryFunctionality ArithmeticFusedBinderAssembly
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureComputedEntry
 ArithmeticFusedInsertionPaths ArithmeticFusedResidualObservation ArithmeticFusedResidualVariable
 ArithmeticFusedResidualResult ArithmeticFusedMemoryResult.
Module ArithmeticFusedTerminalNamedSlot.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module E:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module M:=ArithmeticFusedMemoryResult.ArithmeticFusedMemoryResult.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Local Abbreviation K L:=(ArithmeticWorkerConstructionSetup.source (E.construction L)).
Local Abbreviation row L t u:=(ArithmeticTypedEnvironmentSyntax.replaced (K L) (Succ Zero) (E.depth L) (E.env L) t u).
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation ret L W seed g u V:=(O.validity W seed g (node Zero (E.depth L) (E.context L) u V)).

Definition point G L W seed g t A x B u V (model:derives G (conditions (K L)))
 (subj:derives G (row L t u)) (class:derives G (row L A V))
 (from_row:derives G (ArithmeticFusedResidualResult.point L W seed g t A x B)):
 derives G (ret L W seed g u V).
Proof.
 pose proof (ArithmeticFusedBinderAssembly.functional G (K L) model) as functional.
 pose proof (and_right _ _ _ (and_left _ _ _ from_row)) as anchored.
 eapply (ArithmeticFusedResidualVariable.move_root _ W seed g (E.depth L) (E.context L) x B);[apply eq_reflexivity| | |exact (and_right _ _ _ (and_right _ _ _ from_row))].
 - exact (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker (K L))
    (Succ Zero) (E.depth L) (E.env L) t x u functional (and_left _ _ _ (and_left _ _ _ anchored)) subj).
 - exact (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker (K L))
    (Succ Zero) (E.depth L) (E.env L) A B V functional (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ anchored))) class).
Defined.
Definition named G orig P tick L W bound seed g t A u V (model:derives G (conditions (K L)))
 (subj:derives G (row L t u)) (class:derives G (row L A V))
 (result:derives G (M.result orig P tick L W bound seed g t A)):
 derives G (ret L W seed g u V).
Proof.
 pose proof (push 2 bound G _ model) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 bound G _ subj) as ss;unfold raise in ss;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in ss.
 pose proof (push 2 bound G _ class) as aa;unfold raise in aa;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in aa.
 eapply M.eliminate;[|exact result]. unfold raise;rewrite O.validity_ren,ArithmeticFusedInsertionPaths.node_ren.
 eapply (point _ (E.lift 2 L) (W.up0 2 W) (up 2 seed) (up 2 g) (up 2 t) (up 2 A) (Var 1) (Var 0));
 [apply under;exact mm|apply under;exact ss|apply under;exact aa|eapply and_left;apply here].
Defined.
End ArithmeticFusedTerminalNamedSlot.
Print Assumptions ArithmeticFusedTerminalNamedSlot.named.
