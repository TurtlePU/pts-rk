(** The strict source premise keeps the full captured readback depth in its window. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticAdditionOrder ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingRowDescent ArithmeticFusedBinderAllowance ArithmeticFusedGradedLookup ArithmeticFusedPathBudget
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyBinder
 ArithmeticFusedFutureSourceMemory ArithmeticFusedApplicationRange ArithmeticFusedSourceRange
 ArithmeticFusedMemorySource ArithmeticFusedMemoryPremise ArithmeticFusedTerminalNamedSlot
 ArithmeticFusedTerminalReserve ArithmeticFusedMemoryHorizon ArithmeticDiscreteOrder ArithmeticAdditionAssociativity
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFusedFutureWindow
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld ArithmeticFusedResidualObservation
 ArithmeticFusedInsertionPaths ArithmeticFusedEnvironmentWidth ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedPrepaidBudget.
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
Definition promote_to G Q seed g h n D (order:derives G (Le g h)) (state:derives G (L.state Q seed g n D)):
 derives G (L.state Q seed h n D).
Proof. apply and_intro;[|eapply and_right;exact state]. eapply transitive;[eapply and_left;exact state|].
 apply ArithmeticFusedBinderAllowance.cap_monotone,order. Defined.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation at_window s v h:=(ArithmeticFusedFutureGuardedFrame.worlds s (ArithmeticFusedFutureWindow.narrow v h Zero)).
Local Abbreviation rr s v t u:=(ArithmeticTypedEnvironmentSyntax.replaced (K s) one (depth v) (env v) t u).
Local Abbreviation validity s v seed h g u V:=(ArithmeticFusedResidualObservation.validity (at_window s v h) seed g
 (ArithmeticFusedInsertionPaths.node Zero (depth v) (ArithmeticFusedFutureFrameEntries.context v) u V)).
Section Original.
Context (G:list formula) (O:ArithmeticHereditaryNormalSetup.parameters) (s:setup) (v:frame) (w Z seed g M0 j T Lt e f B u A:term)
 (ready:C.ready G s v w Z)
 (ih:derives G (M.rows false (family s v w Z) (M.Retained seed O) M0 (remaining v) j))
 (rows:derives G (R.state (origin s) j T Lt))
 (bt:derives G (Le T (R.pool_limit (origin s)))) (bl:derives G (Le Lt (R.pool_limit (origin s))))
 (function:derives G (row (origin s) Lt (arity v) (domain v) f B))
 (operand:derives G (row (origin s) Lt (arity v) (domain v) u A))
 (reach:derives G (Le (S0.reserve e M0 (Succ j)) (remaining v)))
 (root:derives G (L.state (target s) seed g (depth v) (ArithmeticFusedFutureFrameEntries.context v)))
 (memory:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f u))).
Definition argument p h y V (extent:derives G (Le p (Succ M0)))
 (advance:derives G (Le g h)) (room:derives G (Le (Add h j) (R.carrier (origin s))))
 (subj:derives G (rr s v u y)) (class:derives G (rr s v A V)):
 derives G (validity s v seed (Add p e) h y V).
Proof.
 pose proof (transitive _ _ _ _ (S0.debit G e M0 j p extent) reach) as paid.
 eapply ArithmeticFusedTerminalReserve.named;[eapply ArithmeticWorkerConstructionSetup.source_conditions;
   exact (and_left _ _ _ (and_right _ _ _ (C.facts ready C.Funding)))|exact subj|exact class|].
 eapply P.select_window;[exact ready| | | |exact (promote_to _ _ _ _ _ _ _ advance root)|exact memory|exact nf].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact paid].
 - exact (M.child_within G (family s v w Z) (M.Retained seed O) M0 (remaining v) j T Lt (Add p e) h
        (arity v) (domain v) f B ih rows bt bl function paid room).
 - exact (M.child_within G (family s v w Z) (M.Retained seed O) M0 (remaining v) j T Lt (Add p e) h
        (arity v) (domain v) u A ih rows bt bl operand paid room).
Defined.
Definition full_window y V (selected:M0=ArithmeticFusedMemoryHorizon.step O)
 (grade:derives G (Le (Add g (Succ j)) (R.carrier (origin s))))
 (subj:derives G (rr s v u y)) (class:derives G (rr s v A V)):
 derives G (validity s v seed (Add (R.carrier O) e) (Succ g) y V).
Proof.
 eapply argument;[rewrite selected;apply successor_right,reflexive|apply successor_right,reflexive|
 exact (ArithmeticFusedPathBudget.descend G g j _ grade)|exact subj|exact class].
Defined.
Definition full_grade y V (selected:M0=ArithmeticFusedMemoryHorizon.step O)
 (room:derives G (Le (Add (Add g (R.carrier O)) j) (R.carrier (origin s))))
 (subj:derives G (rr s v u y)) (class:derives G (rr s v A V)):
 derives G (validity s v seed (Add (R.carrier O) e) (Add g (R.carrier O)) y V).
Proof.
 eapply argument;[rewrite selected;apply successor_right,reflexive|apply ArithmeticAdditionCancellation.extend_right|
 exact room|exact subj|exact class].
Defined.
End Original.
End ArithmeticFusedPrepaidBudget.
Print Assumptions ArithmeticFusedPrepaidBudget.full_window.
Print Assumptions ArithmeticFusedPrepaidBudget.full_grade.
