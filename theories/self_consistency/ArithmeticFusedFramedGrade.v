(** Pay every binder grade of a remembered call from its original physical source credit. *)
From Stdlib Require Import Lists.List Lia.
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticTermTowerBounds ArithmeticProjectedBinderHeight ArithmeticNeutralSquareHeights
 ArithmeticElementaryForwardCapacity ArithmeticElementaryForwardSyntax ArithmeticElementaryReadbackNaturality
 ArithmeticElementaryNormalTypeNaturality ArithmeticJointReadbackExport ArithmeticJointReadbackInitialSetup
 ArithmeticTypedModelSyntax ArithmeticHereditaryNormalSetup ArithmeticFusedZeroSelection ArithmeticFusedZeroApplicationClosure
 ArithmeticFusedReentryCarrier ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureBinderChoice
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow
 ArithmeticFusedEnvironmentWidth ArithmeticFusedPhysicalPrices ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels
 ArithmeticScopePolynomialRecovery ArithmeticPolynomialWorkerScope ArithmeticRawNormalRecoverySyntax
 ArithmeticFusedDomainQuotation ArithmeticOffsetShiftEnvelopes ArithmeticContextLookupModelSyntax ArithmeticFusedContextRecovery
 ArithmeticFusedFutureAnchor ArithmeticFusedBinderAllowance ArithmeticQuoteEnvelopes ArithmeticCallSyntax ArithmeticTypingOffsetSetup ArithmeticFusedGradedLookup ArithmeticFusedGradedFunding ArithmeticTypedModelSyntax ArithmeticFusedCapturedNumerics ArithmeticWorkerBodyRankOneResult ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertionEnvelope ArithmeticFixedOriginInterpretation ArithmeticFusedFramedFunding ArithmeticFusedPrepaidBudgetScale ArithmeticTypingRowDescent.
Set Default Proof Mode "Classic".
Module ArithmeticFusedFramedGrade.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module G0:=ArithmeticFusedGradedFunding.ArithmeticFusedGradedFunding.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation H:=ArithmeticTermTowerBounds.height.
Local Abbreviation tower:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation x0:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation term_bound x:=(ArithmeticTypedModelSyntax.normal_limit (ArithmeticFusedReentryCarrier.terminal x)).
Definition room_wide G s g (mq:derives G (ArithmeticTypingOffsetSetup.conditions (target s))) (bg:derives G (Le g (tower 170 (x0 s)))):
 derives G (ArithmeticFusedGradedLookup.room (target s) (ArithmeticFusedFramedFunding.seed s) (Add g (duration s))).
Proof.
 pose (x:=x0 s);pose (base:=tower 170 x).
 pose (d:=ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s)).
 pose (u:=ArithmeticFusedFutureObserverChoice.input (origin s) (worker s) (width s) (bound s) (price s)).
 assert (root:derives G (Le x base)).
 { change (derives G (Le (tower 0 x) (tower 170 x)));apply ArithmeticTermTowerBounds.height_monotone;lia. }
 assert (w:derives G (Le (width s) base)) by (eapply transitive;[exact (G0.width_in G s)|exact root]).
 assert (h:derives G (Le (duration s) base)) by (eapply transitive;[exact (ArithmeticFusedReentryCarrier.depth G (origin s) (worker s) (duration s) d u)|exact root]).
 assert (dd:derives G (Le d base)) by (eapply transitive;[exact (ArithmeticFusedReentryCarrier.data G (origin s) (worker s) (duration s) d u)|exact root]).
 change (derives G (Le (G0.cost (width s) (duration s) d g (ArithmeticFusedFramedFunding.price0 x)) (Q.scope_bound (target s)))).
 eapply transitive;[exact (G0.price_bound G _ _ _ _ _ base w h dd bg (ArithmeticFusedFramedFunding.price_bound G x))|].
 unfold base;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[eapply ArithmeticTermTowerBounds.height_monotone with (j:=1706);lia|].
 eapply transitive;[exact (G0.source_credit G s)|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ mq)].
Defined.
Definition weighted n g:=Add (Mul (Succ (Succ n)) g) (Succ n).
Definition paid G s O g (mq:derives G (ArithmeticTypingOffsetSetup.conditions (target s)))
 (observer:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound O) (x0 s))) (depth:derives G (Le g (x0 s))):
 derives G (ArithmeticFusedGradedLookup.room (target s) (ArithmeticFusedFramedFunding.seed s)
    (Add (ArithmeticFusedPrepaidBudgetScale.absolute O g) (ArithmeticTypingRowDescent.carrier O))).
Proof.
 pose (n:=ArithmeticHereditaryNormalSetup.normal_bound O). pose (x:=x0 s). pose (v:=fun i:nat=>match i with 0=>n|_=>g end).
 assert (within:forall i,derives G (Le (v i) x)) by (intros [|i];[exact observer|exact depth]).
 pose proof (ArithmeticTermTowerBounds.expression_bound (weighted (Var 0) (Var 1)) G v x within) as h.
 assert (b:derives G (Le (weighted n g) (tower 170 x))).
 { eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;cbv [H ArithmeticTermTowerBounds.height weighted];lia]. }
 eapply ArithmeticFusedGradedLookup.room_at;[apply ArithmeticAdditionCancellation.extend_right|exact (room_wide G s (weighted n g) mq b)].
Defined.
End ArithmeticFusedFramedGrade.
Print Assumptions ArithmeticFusedFramedGrade.paid.
