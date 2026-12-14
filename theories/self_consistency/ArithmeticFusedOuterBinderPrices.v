(** Use the same funded semantic seed at rank one and rank zero. Physical
    output bounds and the initial successor depth fit the frozen width. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureGuardedCompletion ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedPhysicalPrices ArithmeticFusedFutureWindow
 ArithmeticFusedFutureObserverChoice ArithmeticFusedReentryCarrier ArithmeticFusedCapturedNumerics ArithmeticFusedZeroSelection
 ArithmeticFusedFramedReprice ArithmeticFusedFramedFunding ArithmeticFusedFramedPrices ArithmeticFusedFramedGrade ArithmeticFusedGradedLookup
 ArithmeticFusedIndexedProductAssembly ArithmeticFusedIndexedProductEdge ArithmeticFusedIndexedProductValidity ArithmeticFusedFramedLambdaAssembly
 ArithmeticFusedEnvironmentWidth ArithmeticFusedGradedFunding ArithmeticFusedPrepaidBudgetScale ArithmeticWorkerBodyRankOneResult
 ArithmeticFusedResidualObservation ArithmeticFusedFramedTerminalProduct ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters.
Module ArithmeticFusedOuterBinderPrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation x0:=ArithmeticFusedCapturedNumerics.carrier. Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed.
Definition width0 s:=ArithmeticFusedFramedFunding.width0 (x0 s).
Definition price0 s:=ArithmeticFusedFramedFunding.price0 (x0 s).
Definition size s:=invoke Scope [price0 s;price0 s].
Definition world s v:=ArithmeticFusedFramedTerminalProduct.at_price (ArithmeticFusedFutureGuardedFrame.worlds s v) (price0 s).
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code. Local Abbreviation absolute:=ArithmeticFusedPrepaidBudgetScale.absolute.
Local Abbreviation grade s a i:=(fact (ArithmeticTypingOffsetParameters.src_original (target s))
 (Succ (ArithmeticTypingOffsetParameters.src_bound (target s))) Natural [a;i]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Section Funds.
Context (G:list formula) (s:setup) (v:frame) (w Z:term) (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z).
Let old:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Started.
Definition physical:derives G (Le (ArithmeticFusedEnvironmentWidth.limit (bound s)) (x0 s)).
Proof.
 eapply transitive with (t:=price s).
 - rewrite (ArithmeticFusedFutureFamilyContext.price_eq ready);unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick.
 - eapply transitive;[|apply ArithmeticFusedReentryCarrier.input].
   unfold ArithmeticFusedFutureObserverChoice.input;ArithmeticFusedZeroSelection.pick.
Defined.
Definition span:derives G (Le (Add (Succ (depth v)) (remaining v)) (width0 s)).
Proof.
 unfold width0,ArithmeticFusedFramedFunding.width0.
 eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticSuccessorDeductions.successor_monotone.
 eapply transitive;[exact (ArithmeticFusedPhysicalPrices.physical_depth G s v w Z ready (remaining v) (reflexive _ _))|].
 eapply transitive;[apply ArithmeticFusedGradedFunding.bound_in|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition fits t (b:derives G (Le t (ArithmeticFusedEnvironmentWidth.limit (bound s)))):derives G (Le t (width0 s)).
Proof. eapply transitive;[exact b|]. eapply transitive;[exact physical|]. apply successor_right,ArithmeticDigitBounds.extend_left. Defined.
Definition from_physical seed0 g x (h:derives G (ArithmeticFusedResidualObservation.validity (ArithmeticFusedFutureGuardedFrame.worlds s v) seed0 g x)):
 derives G (ArithmeticFusedResidualObservation.validity (world s v) seed0 g x).
Proof. apply ArithmeticFusedFramedReprice.validity;[|exact h].
 pose proof (ArithmeticFusedFutureGuardedCompletion.ready G s v (ArithmeticFusedFutureFamilyContext.price_eq ready)
   (ArithmeticFusedFutureFamilyContext.bound_eq ready) old) as room;field room.
Defined.
Definition to_physical seed0 g x (h:derives G (ArithmeticFusedResidualObservation.validity (world s v) seed0 g x)):
 derives G (ArithmeticFusedResidualObservation.validity (ArithmeticFusedFutureGuardedFrame.worlds s v) seed0 g x).
Proof. exact (ArithmeticFusedFramedReprice.validity G (world s v) (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed0 g x
 (ArithmeticFusedFramedPrices.world_room G s v w Z (target_depth v) (remaining v) ready) h). Defined.
Definition fixed O g Y B a i b j (src:=ArithmeticTypingOffsetParameters.src_bound (target s))
 (hg:derives G (Le g (x0 s))) (ho:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound O) (x0 s)))
 (na:derives G (grade s a i)) (ba:derives G (Le (unary TSort a) src))
 (nb:derives G (grade s b j)) (bb:derives G (Le (unary TSort b) src)):
 derives G (ArithmeticFusedFramedLambdaAssembly.static (world s v) (width0 s) (size s) (seed s) (absolute O g)
   (depth v) (context v) Y B a i b j).
Proof.
 pose proof (ArithmeticFusedFutureWindow.prefix G s v old) as mq.
 pose proof (ArithmeticFusedFramedPrices.declaration G s) as costs.
 pose proof (ArithmeticFusedFramedGrade.paid G s O g mq ho hg) as fund.
 assert (fg:derives G (ArithmeticFusedGradedLookup.room (target s) (seed s) (absolute O g))) by
  (eapply ArithmeticFusedGradedLookup.room_at;[apply ArithmeticAdditionCancellation.extend_right|exact fund]).
 assert (cw:derives G (Le (code (width0 s)) (price0 s))) by apply ArithmeticDigitBounds.extend_left.
 assert (ww:derives G (Le (width0 s) (price0 s))) by apply ArithmeticAdditionCancellation.extend_right.
 assert (sc:derives G (Le (code (width0 s)) (seed s))) by (eapply transitive;[exact cw|apply ArithmeticFusedFramedPrices.value]).
 assert (fee:derives G (Le (ArithmeticFusedIndexedProductValidity.fee (price0 s)) src)) by
  (eapply transitive;[|apply ArithmeticFusedFramedFunding.quotation];apply ArithmeticAdditionOrder.right_monotone,ArithmeticDigitBounds.extend_left).
 unfold ArithmeticFusedFramedLambdaAssembly.static,ArithmeticFusedIndexedProductAssembly.rates,ArithmeticFusedIndexedProductEdge.funding;
 repeat first [exact mq|exact fg|exact ww|exact cw|exact sc|solve [field costs]|exact fee|exact na|exact ba|exact nb|exact bb|apply and_intro].
Defined.
End Funds.
End ArithmeticFusedOuterBinderPrices.
Print Assumptions ArithmeticFusedOuterBinderPrices.fixed.
Print Assumptions ArithmeticFusedOuterBinderPrices.span.
