(** Read strictly earlier weighted rows in the same fixed physical box. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOuterWindow ArithmeticEquality ArithmeticFusedIndexedMemoryFamily ArithmeticFusedIndexedMemoryResult ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudget ArithmeticFusedPathBudget ArithmeticFusedMemoryHorizon ArithmeticFusedMemoryPremise ArithmeticFusedPrepaidBudgetWindow StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticRelativeHornActions ArithmeticRelativeHornArguments
 ArithmeticHereditaryNormalSetup ArithmeticNormalViews ArithmeticBinaryConstructors ArithmeticNormalAtomicView
 ArithmeticAtomicNormalPromotion ArithmeticTypingRowDescent ArithmeticFusedFutureSourceNormality
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilyInstance
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureGuardedFrame ArithmeticFusedEnvironmentWidth
 ArithmeticFusedSourceRange ArithmeticFusedGradedLookup ArithmeticFusedGradedFunding ArithmeticFusedGradedSource
 ArithmeticFusedApplicationRange ArithmeticFusedFutureSourceMemory ArithmeticFusedMemorySource ArithmeticFusedMemoryResult
 ArithmeticFusedMemoryFamily ArithmeticFusedGradedFamily ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyActions
 ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureWindow ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticOffsetIdentityBudget ArithmeticFusedFutureComputedEntry ArithmeticFusedMemoryLeaf
 ArithmeticFusedFutureMemoryBinder ArithmeticFusedFutureBinderReturn ArithmeticSupportedLiftResult.
Module ArithmeticFusedOuterEarlier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation mem:=ArithmeticFusedFutureSourceMemory.memory.
Local Abbreviation normal:=ArithmeticFusedFutureFamilyBinder.normal.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation row O L k D t A:=(ArithmeticCheckerFacts.fact L (ArithmeticTypingRowDescent.carrier O) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;D;t;A]).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp).

Local Abbreviation rn:=rename_term.
Local Abbreviation coords:=ArithmeticFusedFutureFamilyInstance.coordinates.
Local Abbreviation on_frame O s v seed0 g:=(ArithmeticFusedIndexedMemoryResult.result O (source s) (tick v) (local s v)
 (worlds s v) (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed0 g).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in field K].
Local Abbreviation PF s v w cash Z:=(ArithmeticFusedFutureFamilyInstance.family s (source_depth v) (target_depth v) w cash Z).
Local Abbreviation family s v w Z O seed0 g:=(ArithmeticFusedMemoryFamily.Family (ArithmeticFusedGradedFamily.Family
  (PF s v w (remaining v) Z) seed0 g) O).
Definition use G O s v w Z seed0 g t A (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z)
 (ih:derives G (ArithmeticFusedIndexedMemoryFamily.spec (family s v w Z O seed0 g) (arity v) (domain v) t A))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) seed0 g (depth v) (context v)))
 (memory:derives G (mem O s v)) (nf:derives G (normal s (arity v) t)):
 derives G (on_frame O s v seed0 g t A).
Proof.
 eapply (ArithmeticFusedIndexedMemoryFamily.use G (family s v w Z O seed0 g) (coords (physical s) v) (arity v) (domain v) t A);
 [exact (ArithmeticFusedFutureFamilyContext.fields ready)|exact ih| |exact nf].
 apply and_intro.
 - apply and_intro;[|exact root].
   eapply ArithmeticFusedFutureFamilyInstance.collect_concrete;[exact (ArithmeticFusedFutureFamilyContext.clock_eq ready)|exact (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Started)|exact (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Retained)|
     exact (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Profile)|exact (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Window)].
 - rewrite ArithmeticFusedMemoryFamily.memory_at,ArithmeticFusedFutureFamilyInstance.coordinates_setup,ArithmeticFusedFutureFamilyInstance.coordinates_frame by exact (ArithmeticFusedFutureFamilyContext.clock_eq ready). exact memory.
Defined.
Definition strict G O s v w Z cash seed0 g j T L e I0 t A
 (ready:ArithmeticFusedFutureFamilyContext.ready G s (ArithmeticFusedFutureWindow.narrow v (Add (ArithmeticFusedPrepaidBudgetScale.stride O) e) I0) w Z)
 (ih:derives G (ArithmeticFusedIndexedMemoryFamily.rows false (PF s v w cash Z) (ArithmeticFusedMemorySource.Retained seed0 O)
  (ArithmeticFusedMemoryHorizon.step O) cash j))
 (rows:derives G (ArithmeticTypingRowDescent.state (origin s) j T L))
 (bt:derives G (Le T (ArithmeticTypingRowDescent.pool_limit (origin s)))) (bl:derives G (Le L (ArithmeticTypingRowDescent.pool_limit (origin s))))
 (typed:derives G (row (origin s) L (arity v) (domain v) t A))
 (reach:derives G (Le (ArithmeticFusedSourceRange.reserve e (ArithmeticFusedMemoryHorizon.step O) (Succ j)) cash))
 (grade:derives G (Le (Add g (Succ j)) (ArithmeticTypingRowDescent.carrier (origin s))))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) seed0 (ArithmeticFusedPrepaidBudgetScale.absolute O g) (depth v) (context v)))
 (memory:derives G (mem O s v)) (nf:derives G (normal s (arity v) t)):
 derives G (on_frame O s (ArithmeticFusedFutureWindow.narrow v (Add (ArithmeticFusedPrepaidBudgetScale.stride O) e) I0) seed0 (ArithmeticFusedPrepaidBudgetScale.absolute O (Succ g)) t A).
Proof.
 pose (paid:=transitive _ _ _ _ (ArithmeticFusedSourceRange.debit G e (ArithmeticFusedMemoryHorizon.step O) j (ArithmeticFusedPrepaidBudgetScale.stride O) (reflexive _ _)) reach).
 eapply use;[exact ready| | |exact memory|exact nf].
 - exact (ArithmeticFusedIndexedMemoryFamily.child G (PF s v w cash Z) (ArithmeticFusedMemorySource.Retained seed0 O) (ArithmeticFusedMemoryHorizon.step O) cash j T L
   (Add (ArithmeticFusedPrepaidBudgetScale.stride O) e) (Succ g) (arity v) (domain v) t A ih rows bt bl typed paid (ArithmeticFusedPathBudget.descend G g j _ grade)).
 - eapply ArithmeticFusedPrepaidBudget.promote_to;[|exact root].
   eapply right_equality;[apply ArithmeticEquality.symmetry,ArithmeticFusedPrepaidBudgetScale.strict|apply ArithmeticAdditionCancellation.extend_right].
Defined.
End ArithmeticFusedOuterEarlier.
Print Assumptions ArithmeticFusedOuterEarlier.use.
Print Assumptions ArithmeticFusedOuterEarlier.strict.
