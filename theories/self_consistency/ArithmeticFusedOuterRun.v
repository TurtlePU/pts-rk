(** Apply the weighted induction on the original typing table at a selected
    physical frame. All grade, leaf and memory setup comes from that frame. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticOffsetIdentityBudget
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyBinder
 ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureSourceMemory
 ArithmeticFusedFutureBinderChoice ArithmeticFusedOuterSetup ArithmeticFusedOuterGrade ArithmeticFusedOuterEarlier
 ArithmeticFusedIndexedMemoryDispatch ArithmeticFusedIndexedMemoryResult ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFramedFunding ArithmeticFusedMemorySource ArithmeticFusedMemoryHorizon ArithmeticFusedSourceRange
 ArithmeticFusedEnvironmentWidth ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudget ArithmeticTypingRowDescent.
Module ArithmeticFusedOuterRun.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation pf s v w cash Z:=(ArithmeticFusedFutureFamilyInstance.family s (source_depth v) (target_depth v) w cash Z).
Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed.
Definition run G s v w cash Z O t A (r:ArithmeticFusedFutureFamilyContext.ready G s v w Z)
 (mo:derives G (conditions O)) (credit:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (time:derives G (Le (Add (ArithmeticFusedFutureBinderChoice.source (origin s)) cash) (duration s)))
 (span:derives G (Le (ArithmeticFusedSourceRange.reserve (remaining v) (ArithmeticFusedMemoryHorizon.step O)
   (ArithmeticTypingRowDescent.carrier (origin s))) cash))
 (mem:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) t))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin s) (arity v) (domain v) t A))
 (rules:ArithmeticFusedIndexedMemoryDispatch.critical G (pf s v w cash Z)
   (ArithmeticFusedMemorySource.Retained (seed s) O) (ArithmeticFusedMemoryHorizon.step O) cash):
 derives G (ArithmeticFusedIndexedMemoryResult.result O (source s) (tick v) (local s v)
  (ArithmeticFusedFutureGuardedFrame.worlds s v) (ArithmeticFusedEnvironmentWidth.limit (bound s)) (seed s)
  (ArithmeticFusedPrepaidBudgetScale.absolute O Zero) t A).
Proof.
 pose (cfg:=ArithmeticFusedOuterSetup.at_frame G s v w Z cash r time).
 pose proof (ArithmeticFusedIndexedMemoryDispatch.original_typing G (pf s v w cash Z)
  (ArithmeticFusedMemorySource.Retained (seed s) O) (ArithmeticFusedMemoryHorizon.step O) cash (remaining v)
  (arity v) (domain v) t A (ArithmeticFusedOuterSetup.leaves _ _ _ _ _ _ _ _ _ cfg mo credit) rules typed span) as row.
 eapply ArithmeticFusedOuterEarlier.use;[exact r|exact row| |exact mem|exact nf].
 eapply ArithmeticFusedPrepaidBudget.promote_to;[apply zero|exact (ArithmeticFusedOuterGrade.root _ _ _ _ _ r)].
Defined.
End ArithmeticFusedOuterRun.
Print Assumptions ArithmeticFusedOuterRun.run.
