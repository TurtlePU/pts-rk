(** Fixed budget for all binders in the frozen worker, including paid graded insertions. *)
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
 ArithmeticFusedFutureAnchor ArithmeticFusedBinderAllowance ArithmeticQuoteEnvelopes ArithmeticCallSyntax ArithmeticTypingOffsetSetup ArithmeticFusedGradedLookup ArithmeticFusedGradedFunding ArithmeticTypedModelSyntax ArithmeticFusedCapturedNumerics ArithmeticWorkerBodyRankOneResult ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertionEnvelope ArithmeticFixedOriginInterpretation.
Set Default Proof Mode "Classic".
Module ArithmeticFusedFramedFunding.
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
Definition width0 x:=Succ (Add (term_bound x) x).
Definition price0 x:=Add (width0 x) (code (width0 x)).
Lemma price_sub x f:subst_term f (price0 x)=price0 (subst_term f x).
Proof. unfold price0,width0;cbn [subst_term];rewrite ArithmeticWorkerBodyRankOneResult.code_subst;
 cbn [subst_term];rewrite ArithmeticTypedModelSyntax.normal_limit_subst,ArithmeticFusedReentryCarrier.terminal_sub;reflexivity. Qed.
Local Opaque ArithmeticTermTowerBounds.height ArithmeticTermTowerBounds.iterate.
Lemma price_height:H (price0 (Var 0))<=170.
Proof. ltac2:(lazy_match! goal with [|-ArithmeticTermTowerBounds.height ?t <= _]=>
 let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in rewrite $p;ltac1:(lia) end). Qed.
Definition price_bound G x:derives G (Le (price0 x) (tower 170 x)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (price0 (Var 0)) G (fun _=>x) x (fun _=>reflexive _ _)) as h.
 rewrite price_sub in h;eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone,price_height].
Defined.
Definition quotation_cost x:=Add (ArithmeticPolynomialWorkerScope.capacity (price0 x))
 (Add (ArithmeticFusedDomainQuotation.small (price0 x)) (ArithmeticFusedDomainQuotation.capacity (price0 x))).
Lemma quotation_sub x f:subst_term f (quotation_cost x)=quotation_cost (subst_term f x).
Proof. unfold quotation_cost,ArithmeticFusedDomainQuotation.capacity,ArithmeticFusedDomainQuotation.small;
 cbn [subst_term];rewrite ArithmeticPolynomialWorkerScope.capacity_subst,ArithmeticQuoteEnvelopes.limit_subst,
 !ArithmeticRawNormalRecoverySyntax.limit_subst,!ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite !price_sub;reflexivity. Qed.
Lemma quotation_height:H (quotation_cost (Var 0))<=1706.
Proof. ltac2:(lazy_match! goal with [|-ArithmeticTermTowerBounds.height ?t <= _]=>
 let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in rewrite $p;ltac1:(lia) end). Qed.
Definition seed s:=Add (ArithmeticFusedPhysicalPrices.prefix_bound s)
 (Exp (ArithmeticOffsetShiftEnvelopes.exponent (duration s) (price0 (x0 s)) (price0 (x0 s)))).
Definition room G s g (mq:derives G (ArithmeticTypingOffsetSetup.conditions (target s))) (bg:derives G (Le g (x0 s))):
 derives G (ArithmeticFusedGradedLookup.room (target s) (seed s) (Add g (duration s))).
Proof.
 pose (x:=x0 s);pose (base:=tower 170 x).
 pose (d:=ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s)).
 pose (u:=ArithmeticFusedFutureObserverChoice.input (origin s) (worker s) (width s) (bound s) (price s)).
 assert (root:derives G (Le x base)).
 { change (derives G (Le (tower 0 x) (tower 170 x)));apply ArithmeticTermTowerBounds.height_monotone;lia. }
 assert (w:derives G (Le (width s) base)) by (eapply transitive;[exact (G0.width_in G s)|exact root]).
 assert (h:derives G (Le (duration s) base)) by (eapply transitive;[exact (ArithmeticFusedReentryCarrier.depth G (origin s) (worker s) (duration s) d u)|exact root]).
 assert (dd:derives G (Le d base)) by (eapply transitive;[exact (ArithmeticFusedReentryCarrier.data G (origin s) (worker s) (duration s) d u)|exact root]).
 change (derives G (Le (G0.cost (width s) (duration s) d g (price0 x)) (Q.scope_bound (target s)))).
 eapply transitive;[exact (G0.price_bound G _ _ _ _ _ base w h dd (transitive _ _ _ _ bg root) (price_bound G x))|].
 unfold base;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[eapply ArithmeticTermTowerBounds.height_monotone with (j:=1706);lia|].
 eapply transitive;[exact (G0.source_credit G s)|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ mq)].
Defined.
Definition quotation G s:derives G (Le (quotation_cost (x0 s)) (Q.src_bound (target s))).
Proof.
 pose (x:=x0 s).
 pose proof (ArithmeticTermTowerBounds.expression_bound (quotation_cost (Var 0)) G (fun _=>x) x (fun _=>reflexive _ _)) as h.
 rewrite quotation_sub in h;eapply transitive;[exact h|].
 eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,quotation_height|exact (G0.source_credit G s)].
Defined.
End ArithmeticFusedFramedFunding.
Print Assumptions ArithmeticFusedFramedFunding.room.
Print Assumptions ArithmeticFusedFramedFunding.quotation.
