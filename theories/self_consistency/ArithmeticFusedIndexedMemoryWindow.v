(** Restore an actual graded source row in its selected physical window. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticFusedIndexedMemoryFamily ArithmeticFusedIndexedMemoryResult ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudget ArithmeticFusedPathBudget ArithmeticFusedMemoryHorizon ArithmeticFusedMemoryPremise ArithmeticFusedPrepaidBudgetWindow StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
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
Module ArithmeticFusedIndexedMemoryWindow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module S0:=ArithmeticFusedSourceRange.ArithmeticFusedSourceRange.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module I:=ArithmeticFusedFutureFamilyInstance.ArithmeticFusedFutureFamilyInstance.
Module N:=ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Module M:=ArithmeticFusedMemorySource.ArithmeticFusedMemorySource.
Module MF:=ArithmeticFusedMemoryFamily.ArithmeticFusedMemoryFamily.
Local Abbreviation seed:=ArithmeticFusedGradedFunding.seed.
Local Abbreviation family s v w Z:=(I.family s (source_depth v) (target_depth v) w (remaining v) Z).
Local Abbreviation state s v g:=(ArithmeticFusedGradedLookup.state (target s) (seed s) g (depth v) (context v)).
Local Abbreviation mem:=ArithmeticFusedFutureSourceMemory.memory.
Local Abbreviation normal:=ArithmeticFusedFutureFamilyBinder.normal.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation result O s v g:=(ArithmeticFusedMemoryResult.result O (source s) (tick v) (local s v)
 (worlds s v) (ArithmeticFusedEnvironmentWidth.limit (bound s)) (seed s) g).
Local Abbreviation row O L k D t A:=(ArithmeticCheckerFacts.fact L (R.carrier O) (N.slot N.Typing) [k;D;t;A]).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp).

Module App:=ArithmeticFusedApplicationRange.ArithmeticFusedApplicationRange.
Module Window:=ArithmeticFusedFutureWindow.ArithmeticFusedFutureWindow.
Local Abbreviation rn:=rename_term.
Local Abbreviation coords:=I.coordinates.
Local Abbreviation next_family O s v w Z e seed0 g:=(MF.Family
 (ArithmeticFusedGradedFamily.Family (S0.window (App.family s v w Z) e) seed0 g) O).
Local Abbreviation on_frame O s v seed0 g:=(ArithmeticFusedIndexedMemoryResult.result O (source s) (tick v) (local s v)
 (worlds s v) (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed0 g).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in field K].
Definition at_window G O s v w Z e seed0 g t A ins (ready:C.ready G s v w Z)
 (win:derives G (Window.point s v e ins)) (bi:derives G (Le ins (App.capacity s)))
 (ih:derives G (ArithmeticFusedIndexedMemoryFamily.spec (next_family O s v w Z e seed0 g) (arity v) (domain v) t A))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) seed0 g (depth v) (context v)))
 (memory:derives G (mem O s v)) (nf:derives G (normal s (arity v) t)):
 derives G (on_frame O s (Window.narrow v e ins) seed0 g t A).
Proof.
 pose (next:=Window.narrow v e ins).
 eapply (ArithmeticFusedIndexedMemoryFamily.use G (next_family O s v w Z e seed0 g) (coords (physical s) next) (arity v) (domain v) t A);
   [|exact ih| |exact nf].
 - intros i small;destruct (Nat.eq_dec i 15) as [->|other].
   + eapply transitive;[exact bi|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
     change (derives G (Le (coords (physical s) next i) Z)).
     replace (coords (physical s) next i) with (coords (physical s) v i).
     * exact (C.fields ready i small).
     * unfold next;destruct i as [|i];[reflexivity|];do 14 (destruct i as [|i];[reflexivity|]);lia.
 - apply and_intro.
   + apply and_intro;[|exact root].
     eapply (I.collect_concrete G s next w (App.box s Z)).
     * exact (C.clock_eq ready).
     * exact (and_right _ _ _ win).
     * exact (C.facts ready C.Retained).
     * exact (C.facts ready C.Profile).
     * exact (and_left _ _ _ win).
   + change (derives G (MF.memory (MF.Family (ArithmeticFusedGradedFamily.Family
       (I.family s (source_depth next) (target_depth next) w (remaining next) (App.box s Z)) seed0 g) O)
         (coords (physical s) next) (arity next) (domain next))).
     rewrite MF.memory_at,I.coordinates_setup,I.coordinates_frame by exact (C.clock_eq ready).
     exact memory.
Defined.


Module Rich:=ArithmeticFusedIndexedMemoryFamily.ArithmeticFusedIndexedMemoryFamily.
Module Scale:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
(** Select the original row directly at the table chosen for the next contraction.
    Both outputs retain the same absolute grade and horizon. *)
Definition strict_at G O s v w Z seed0 g j T L e I0 t A (ready:C.ready G s v w Z)
 (ih:derives G (Rich.rows false (App.family s v w Z) (M.Retained seed0 O)
  (ArithmeticFusedMemoryHorizon.step O) (remaining v) j))
 (rows:derives G (R.state (origin s) j T L))
 (bt:derives G (Le T (R.pool_limit (origin s)))) (bl:derives G (Le L (R.pool_limit (origin s))))
 (typed:derives G (row (origin s) L (arity v) (domain v) t A))
 (reach:derives G (Le (S0.reserve e (ArithmeticFusedMemoryHorizon.step O) (Succ j)) (remaining v)))
 (grade:derives G (Le (Add g (Succ j)) (R.carrier (origin s))))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) seed0 (Scale.absolute O g) (depth v) (context v))) (memory:derives G (mem O s v))
 (nf:derives G (normal s (arity v) t)) (bi:derives G (Le I0 (App.capacity s)))
 (win:derives G (Window.point s v (Add (Scale.stride O) e) I0)):
 derives G (on_frame O s (Window.narrow v (Add (Scale.stride O) e) I0) seed0 (Scale.absolute O (Succ g)) t A).
Proof.
 pose (paid:=transitive _ _ _ _ (S0.debit G e (ArithmeticFusedMemoryHorizon.step O) j (Scale.stride O) (reflexive _ _)) reach).
 eapply at_window;[exact ready|exact win|exact bi| | |exact memory|exact nf].
 - exact (Rich.child G (App.family s v w Z) (M.Retained seed0 O) (ArithmeticFusedMemoryHorizon.step O) (remaining v) j T L
   (Add (Scale.stride O) e) (Succ g) (arity v) (domain v) t A ih rows bt bl typed paid (ArithmeticFusedPathBudget.descend G g j _ grade)).
 - eapply ArithmeticFusedPrepaidBudget.promote_to;[|exact root].
   eapply right_equality;[apply ArithmeticEquality.symmetry,Scale.strict|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition strict G O s v w Z:=strict_at G O s v w Z (seed s).
End ArithmeticFusedIndexedMemoryWindow.
Print Assumptions ArithmeticFusedIndexedMemoryWindow.strict.
