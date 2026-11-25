(** Start the funded grade state on an actual weighted frame. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedFramedFunding ArithmeticFusedCapturedNumerics ArithmeticFusedFutureBinderChoice ArithmeticFusedReentryCarrier ArithmeticWorkerBodyRankOneResult ArithmeticTypedModelSyntax ArithmeticCallSyntax ArithmeticOffsetShiftEnvelopes StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetCarrier ArithmeticStructuralCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureFrameAnchor ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureGuardedQuotation
 ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureComputedEntry
 ArithmeticFusedEnvironmentWidth ArithmeticFusedPhysicalPrices ArithmeticFusedFutureWindow
 ArithmeticFusedGradedFunding ArithmeticFusedGradedLookup ArithmeticFusedAnnotationStart
 ArithmeticFusedRankOneReplaceBound ArithmeticFusedGradedFamily ArithmeticFusedResidualResult.
Module ArithmeticFusedOuterGrade.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let c:=constr:(and_right _ _ _ H) in field c].
Lemma price_ren x f:rename_term f (ArithmeticFusedFramedFunding.price0 x)=ArithmeticFusedFramedFunding.price0 (rename_term f x).
Proof. unfold ArithmeticFusedFramedFunding.price0,ArithmeticFusedFramedFunding.width0;cbn [rename_term].
 rewrite ArithmeticWorkerBodyRankOneResult.code_rename;cbn [rename_term];rewrite ArithmeticTypedModelSyntax.normal_limit_rename,ArithmeticFusedReentryCarrier.terminal_ren;reflexivity. Qed.
Lemma seed_ren s f:rename_term f (ArithmeticFusedFramedFunding.seed s)=ArithmeticFusedFramedFunding.seed (move_setup f s).
Proof. unfold ArithmeticFusedFramedFunding.seed,ArithmeticFusedPhysicalPrices.prefix_bound,ArithmeticFusedFutureObserverChoice.context_head;cbn [rename_term].
 rewrite ArithmeticCallSyntax.invoke_rename,ArithmeticOffsetShiftEnvelopes.exponent_rename,price_ren,ArithmeticFusedCapturedNumerics.carrier_ren.
 cbn [map rename_term];rewrite ArithmeticFusedFutureBinderChoice.data_ren;reflexivity. Qed.
Section Physical.
Variables (G:list formula) (s:setup) (v:frame) (w Z:term) (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z).
Let started:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Started.
Let m:=ArithmeticFusedFutureWindow.prefix G s v started.
Let frame0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ started))).
Let prefix:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame0))).
Local Abbreviation state g := (ArithmeticFusedGradedLookup.state (target s) (ArithmeticFusedFramedFunding.seed s) g).
Definition root : derives G (state Zero (depth v) (context v)).
Proof.
 eapply ArithmeticFusedGradedLookup.enter;[exact m|eapply ArithmeticFusedGradedLookup.room_at;[apply zero|exact (ArithmeticFusedFramedFunding.room G s Zero m (zero _ _))]| |].
 - eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticTypingOffsetInsertion.scope_target;exact m|
     apply ArithmeticTypingOffsetModels.scope_original;exact m|apply ArithmeticTypingOffsetModels.target_original;exact m|].
   exact (ArithmeticFusedFutureGuardedLeaves.context_scope G s v started).
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   unfold ArithmeticFusedPhysicalPrices.prefix_bound,ArithmeticFusedFutureObserverChoice.context_head.
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   apply ArithmeticStructuralCallBounds.pair_monotone.
   + eapply left_equality;[apply ArithmeticEquality.symmetry;field prefix|].
     eapply ArithmeticFusedFutureFrameAnchor.depth_bound;[exact frame0|field started].
   + apply ArithmeticStructuralCallBounds.pair_monotone;[|apply reflexive].
     eapply transitive;[field frame0|]. eapply ArithmeticFusedFutureFrameAnchor.data_bound;exact frame0.
Defined.
End Physical.
End ArithmeticFusedOuterGrade.
Print Assumptions ArithmeticFusedOuterGrade.root.
