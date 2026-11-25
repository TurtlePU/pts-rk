(** A strict source application pays simultaneously for the full remembered
    binder grade and physical insertion window. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticAdditionOrder ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingRowDescent ArithmeticFusedBinderAllowance ArithmeticFusedGradedLookup ArithmeticFusedPathBudget
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyBinder
 ArithmeticFusedFutureSourceMemory ArithmeticFusedApplicationRange ArithmeticFusedSourceRange
 ArithmeticFusedMemorySource ArithmeticFusedMemoryPremise ArithmeticFusedTerminalNamedSlot
 ArithmeticFusedPrepaidBudget ArithmeticFusedPrepaidBudgetScale ArithmeticFusedTerminalProductGrades
 ArithmeticFusedTerminalReserve ArithmeticFusedMemoryHorizon
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFusedFutureWindow
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld ArithmeticFusedResidualObservation
 ArithmeticFusedInsertionPaths ArithmeticFusedEnvironmentWidth ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedPrepaidBudgetArgument.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Import ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module M:=ArithmeticFusedMemorySource.ArithmeticFusedMemorySource.
Module P:=ArithmeticFusedMemoryPremise.ArithmeticFusedMemoryPremise.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module S0:=ArithmeticFusedSourceRange.ArithmeticFusedSourceRange.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Local Abbreviation family:=ArithmeticFusedApplicationRange.family.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation row O Lt k D t A:=(ArithmeticCheckerFacts.fact Lt (R.carrier O)
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;D;t;A]).
Local Abbreviation app:=(binary TApp).
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation at_window s v h:=(ArithmeticFusedFutureGuardedFrame.worlds s (ArithmeticFusedFutureWindow.narrow v h Zero)).
Local Abbreviation rr s v t u:=(ArithmeticTypedEnvironmentSyntax.replaced (K s) one (depth v) (env v) t u).
Local Abbreviation validity s v seed h g u V:=(ArithmeticFusedResidualObservation.validity (at_window s v h) seed g
 (ArithmeticFusedInsertionPaths.node Zero (depth v) (ArithmeticFusedFutureFrameEntries.context v) u V)).
Module W:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Section Original.
Context (G:list formula) (O:ArithmeticHereditaryNormalSetup.parameters) (s:setup) (v:frame) (w Z seed g j T Lt e f B u A:term)
 (ready:C.ready G s v w Z)
 (ih:derives G (W.rows false (family s v w Z) (M.Retained seed O) (ArithmeticFusedMemoryHorizon.step O) (remaining v) j))
 (rows:derives G (R.state (origin s) j T Lt))
 (bt:derives G (Le T (R.pool_limit (origin s)))) (bl:derives G (Le Lt (R.pool_limit (origin s))))
 (function:derives G (row (origin s) Lt (arity v) (domain v) f B))
 (operand:derives G (row (origin s) Lt (arity v) (domain v) u A))
 (reach:derives G (Le (S0.reserve e (ArithmeticFusedMemoryHorizon.step O) (Succ j)) (remaining v)))
 (root:derives G (L.state (target s) seed (W.absolute O g) (depth v) (ArithmeticFusedFutureFrameEntries.context v)))
 (memory:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f u))).
Let price:=W.stride O.
Let hg:=W.absolute O (Succ g).
Context (grade:derives G (Le (Add g (Succ j)) (R.carrier (origin s)))).
Definition operands:derives G (P.answer O s v (Add price e) seed hg f B u A).
Proof.
 pose proof (transitive _ _ _ _ (S0.debit G e (ArithmeticFusedMemoryHorizon.step O) j price (reflexive _ _)) reach) as paid.
 pose proof (ArithmeticFusedPathBudget.descend G g j _ grade) as next.
 assert (advance:derives G (Le (W.absolute O g) hg)).
 { eapply right_equality;[apply ArithmeticEquality.symmetry,W.strict|apply ArithmeticAdditionCancellation.extend_right]. }
 eapply P.select_window;[exact ready| | | |eapply ArithmeticFusedPrepaidBudget.promote_to;[exact advance|exact root]|exact memory|exact nf].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact paid].
 - exact (W.child G (family s v w Z) (M.Retained seed O) _ (remaining v) j T Lt (Add price e) (Succ g)
        (arity v) (domain v) f B ih rows bt bl function paid next).
 - exact (W.child G (family s v w Z) (M.Retained seed O) _ (remaining v) j T Lt (Add price e) (Succ g)
        (arity v) (domain v) u A ih rows bt bl operand paid next).
Defined.
Definition slot_grade h y V (within:derives G (Le h hg))
 (subj:derives G (rr s v u y)) (class:derives G (rr s v A V)):
 derives G (validity s v seed (Add price e) h y V).
Proof.
 eapply ArithmeticFusedTerminalProductGrades.validity;[exact within|].
 eapply ArithmeticFusedTerminalReserve.named;[eapply ArithmeticWorkerConstructionSetup.source_conditions;
   exact (and_left _ _ _ (and_right _ _ _ (C.facts ready C.Funding)))|exact subj|exact class|exact operands].
Defined.
Definition argument_slot d y V (depth_ok:derives G (Le d (R.carrier O)))
 (subj:derives G (rr s v u y)) (class:derives G (rr s v A V)):
 derives G (validity s v seed (Add price e) (Add (W.absolute O g) d) y V).
Proof.
 eapply slot_grade;[|exact subj|exact class].
 eapply right_equality;[apply ArithmeticEquality.symmetry,W.strict|].
 apply ArithmeticAdditionOrder.right_monotone,successor_right,depth_ok.
Defined.
End Original.
End ArithmeticFusedPrepaidBudgetArgument.
Print Assumptions ArithmeticFusedPrepaidBudgetArgument.operands.
Print Assumptions ArithmeticFusedPrepaidBudgetArgument.argument_slot.
