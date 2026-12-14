(** The sole remaining structural method runs in the actual physical frame
    of the original application. All other source clauses are discharged. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticTypingRowDescent ArithmeticOffsetIdentityBudget
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilySetup
 ArithmeticFusedApplicationRange ArithmeticFusedMemoryHorizon ArithmeticFusedPrepaidBudgetScale
 ArithmeticFusedIndexedMemoryDispatch ArithmeticFusedMemorySource ArithmeticFusedFramedFunding
 ArithmeticFusedZeroSelection ArithmeticFusedZeroSelectionActions ArithmeticFusedOuterObligations ArithmeticFusedOuterBinderBranches ArithmeticFusedOuterApplicationChildren
 ArithmeticFusedOuterApplicationMatrix ArithmeticFusedOuterApplicationFamily ArithmeticFusedCapturedNumerics.
Module ArithmeticFusedOuterPhysicalDispatch.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation physical := ArithmeticFusedOuterApplicationFamily.physical.
Definition application (method:physical) G O s k n w cash Z M
 (mo:derives G (conditions O)) (credit:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (old:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (room:derives G (Le (ArithmeticFusedApplicationRange.capacity s) Z))
 (fit:derives G (Le (ArithmeticFusedPrepaidBudgetScale.stride O) (Succ M))):
 ArithmeticFusedOuterObligations.application G O s k n w cash Z M.
Proof.
 intros j T L x e g K P cfg bo ih st bt bl space dep actual.
 eapply (ArithmeticFusedOuterApplicationMatrix.branch G O s k n w cash Z M j T L x e g
   (ArithmeticFusedOuterApplicationChildren.Stage _ _ _ _ _ _ _ _ _ _ _ _ _ _ cfg ih st bt bl space dep));[|exact actual].
 intros J f mv p rows source.
 eapply ArithmeticFusedOuterApplicationFamily.spec;[exact method|exact rows|exact source| | | | |exact (mv _ fit)].
 - pose proof (mv _ mo) as model;rewrite conditions_rename in model;exact model.
 - pose proof (mv _ credit) as paid;cbn [rename_formula] in paid;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in paid;exact paid.
 - pose proof (mv _ old) as stored;cbn [rename_formula] in stored;rewrite ArithmeticFusedZeroSelectionActions.old_ren in stored;exact stored.
 - pose proof (mv _ room) as cap;cbn [rename_formula] in cap;rewrite ArithmeticFusedApplicationRange.capacity_ren in cap;exact cap.
Defined.
Definition rules (method:physical) G O s k n w cash Z
 (cfg:ArithmeticFusedFutureFamilySetup.configured G s k n w cash Z)
 (mo:derives G (conditions O)) (credit:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (old:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (room:derives G (Le (ArithmeticFusedApplicationRange.capacity s) Z)):
 ArithmeticFusedIndexedMemoryDispatch.critical G (ArithmeticFusedFutureFamilyInstance.family s k n w cash Z)
  (ArithmeticFusedMemorySource.Retained (ArithmeticFusedFramedFunding.seed s) O) (ArithmeticFusedMemoryHorizon.step O) cash.
Proof.
 apply ArithmeticFusedOuterObligations.assemble;[exact cfg|exact (ArithmeticFusedOuterBinderBranches.observer G O s credit)|].
 intros J f mv;eapply application;[exact method| | | | |apply reflexive].
 - pose proof (mv _ mo) as model;rewrite conditions_rename in model;exact model.
 - pose proof (mv _ credit) as paid;cbn [rename_formula] in paid;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in paid;exact paid.
 - pose proof (mv _ old) as stored;cbn [rename_formula] in stored;rewrite ArithmeticFusedZeroSelectionActions.old_ren in stored;exact stored.
 - pose proof (mv _ room) as cap;cbn [rename_formula] in cap;rewrite ArithmeticFusedApplicationRange.capacity_ren in cap;exact cap.
Defined.
End ArithmeticFusedOuterPhysicalDispatch.
Print Assumptions ArithmeticFusedOuterPhysicalDispatch.rules.
