(** The target prefix already prepays all annotation growth and retained-depth enclosure costs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallBounds ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinderPrefixes ArithmeticHereditaryProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations ArithmeticHereditaryNaturalitySetup ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticTypedOffsetPrefix
 ArithmeticFixedOriginInterpretation ArithmeticOffsetSubstitutionSetup ArithmeticSupportedLiftNumerics ArithmeticUniformRawReplacement ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticJointEnvironment
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureCurrent ArithmeticFusedFutureFrameAnchor ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureRankOne ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureEnvironmentStep ArithmeticFusedFutureTyping ArithmeticFusedFutureNaturality ArithmeticFusedFutureSupportedPrior ArithmeticFusedFutureSupportedChild ArithmeticFusedFutureComputedEntry ArithmeticFusedEnvironmentWidth ArithmeticFusedTerminalEnvironment ArithmeticFusedWorkerRow ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroSelection ArithmeticFusedFutureSibling ArithmeticFusedFutureRankOneResult ArithmeticFusedFuturePhysicalChild ArithmeticFusedFutureBinderReturn ArithmeticFusedFuturePhysicalShift ArithmeticFusedBinderAssembly ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation ArithmeticModelCarrier StructuralCodes ArithmeticSupportedLiftResult ArithmeticTypedReplacementSyntax ArithmeticFusedFuturePhysicalAssembly ArithmeticTypedModelSyntax ArithmeticHereditaryNormal ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier ArithmeticQuoteOutputSyntax ArithmeticNormalQuotation ArithmeticRawNormalRecovery ArithmeticNormalizedModelExistence ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticFusedFutureInsertionEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticOffsetShiftEnvelopes ArithmeticShiftEnvelopes ArithmeticCallEnvelope ArithmeticProductComparison ArithmeticFusedFutureGuardedWorld ArithmeticAdditionAssociativity ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticBinaryConstructors.
Module ArithmeticFusedFuturePhysicalGuard.
Import StructuralCodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module V:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module K:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module L:=ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module M:=ArithmeticFusedFutureMapChoice.ArithmeticFusedFutureMapChoice.
Module Y:=ArithmeticFusedFutureCompactChoice.ArithmeticFusedFutureCompactChoice.
Module R:=ArithmeticFusedRankOneReplaySyntax.ArithmeticFusedRankOneReplaySyntax.
Module Z:=ArithmeticFusedFutureLiftedBudget.ArithmeticFusedFutureLiftedBudget.
Module U:=ArithmeticFusedFutureCurrent.ArithmeticFusedFutureCurrent.
Module C:=ArithmeticFusedFutureComputedEntry.ArithmeticFusedFutureComputedEntry.
Local Abbreviation one:=(Succ Zero).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Local Ltac piece H:=solve [field H].
Module H:=ArithmeticFusedFuturePhysicalChild.ArithmeticFusedFuturePhysicalChild.
Module A0:=ArithmeticFusedBinderAssembly.ArithmeticFusedBinderAssembly.
Module T:=ArithmeticFusedFutureBinderReturn.ArithmeticFusedFutureBinderReturn.
Module Narrow:=ArithmeticFusedFutureRankOneResult.ArithmeticFusedFutureRankOneResult.


Local Abbreviation bound:=ArithmeticFusedFuturePhysicalAssembly.credit_limit.
Local Abbreviation visible:=ArithmeticFusedFutureMapChoice.visible.
Local Abbreviation price0:=ArithmeticFusedEnvironmentWidth.limit.
Definition three G m h (fit:derives G (Le h (price0 m))):derives G (Le (Add (Add (price0 m) h) (price0 m)) (bound m)).
Proof. pose (p:=price0 m). eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 unfold bound,ArithmeticFusedFuturePhysicalAssembly.credit_limit,ArithmeticFusedZeroSelection.sum;cbn [fold_right].
 apply ArithmeticAdditionOrder.monotone;[apply reflexive|apply ArithmeticAdditionOrder.monotone].
 - eapply transitive;[exact fit|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound].
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound.
Defined.
Definition funded G O W a C D width h cap n0 (m:=visible width h) (price:=price0 m) (credit:=bound m)
 (P:=B.target_prefix O W C D width m credit h a)
 (hp:derives G (ArithmeticTypingOffsetSetup.conditions P)):derives G (ArithmeticFusedFutureGuardedWorld.room (ArithmeticFusedFutureGuardedWorld.Parameters P n0 cap price)).
Proof.
 pose (raw:=V.input_at O W width m credit h (B.data W C D h)).
 assert (env:derives G (Le (ArithmeticNumericEnvelopes.head_limit credit) (Q.src_bound P))).
 { change (derives G (Le (ArithmeticNumericEnvelopes.head_limit credit) raw));eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];unfold V.input;ArithmeticFusedZeroSelection.pick. }
 assert (cap0:derives G (Le (ArithmeticNumericEnvelopes.head_limit credit) (ArithmeticFixedOriginInterpretation.seed P))).
 { eapply transitive;[exact env|];eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ hp)|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (hh:derives G (Le h price)).
 { eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];eapply transitive with (t:=Add width h);[apply ArithmeticDigitBounds.extend_left|unfold m,visible;ArithmeticFusedZeroSelection.pick]. }
 pose proof (three G m h hh) as fund.
 assert (HC:derives G (Le h credit)) by (eapply transitive;[exact hh|unfold credit,bound,ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick]).
 assert (uc:derives G (Le (Exp (ArithmeticNumericEnvelopes.ambient credit)) (ArithmeticFixedOriginInterpretation.seed P))).
 { eapply transitive;[|exact cap0];apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.level_increases. }
 unfold ArithmeticFusedFutureGuardedWorld.room;apply and_intro.
 - eapply transitive;[apply ArithmeticNumericSlack.ambient_monotone;exact HC|].
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower|exact uc].
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   eapply transitive;[|exact uc];apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone;exact fund.
Defined.
End ArithmeticFusedFuturePhysicalGuard.
Print Assumptions ArithmeticFusedFuturePhysicalGuard.funded.
