(** Reach, lookup recovery and guarded insertion prices at any vertex of
    the source induction using the frozen terminal worker. *)
From Stdlib Require Import Lists.List Lia.
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticScopeCarrier ArithmeticPolynomialWorkerScope ArithmeticScopePolynomialRecovery
 ArithmeticRawNormalRecoverySyntax ArithmeticOffsetShiftEnvelopes ArithmeticShiftEnvelopes ArithmeticFusedDomainQuotation
 ArithmeticWorkerBodyRankOneResult ArithmeticFusedReentryCarrier ArithmeticTypedModelSyntax ArithmeticFusedCapturedNumerics
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters ArithmeticTermTowerBounds
 ArithmeticProjectedBinderHeight ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedCompletion ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice
 ArithmeticFusedFramedFunding ArithmeticFusedGradedFunding ArithmeticFusedGradedLookup ArithmeticFusedFutureWindow.
Set Default Proof Mode "Classic".
Module ArithmeticFusedFramedPrices.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module B:=ArithmeticFusedFramedFunding.ArithmeticFusedFramedFunding.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation x0:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation Hn x:=(ArithmeticTypedModelSyntax.normal_limit (ArithmeticFusedReentryCarrier.terminal x)).
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation expt:=ArithmeticOffsetShiftEnvelopes.exponent.
Local Abbreviation sz s:=(invoke Scope [B.price0 (x0 s);B.price0 (x0 s)]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].
Definition horizon G s:derives G (Le (duration s) (x0 s)).
Proof. exact (ArithmeticFusedReentryCarrier.depth G (origin s) (worker s) (duration s)
 (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s))
 (ArithmeticFusedFutureObserverChoice.input (origin s) (worker s) (width s) (bound s) (price s))). Defined.
Definition base G s n e (bn:derives G (Le n (Hn (x0 s)))) (be:derives G (Le e (duration s))):
 derives G (Le (Add (Succ n) e) (B.width0 (x0 s))).
Proof. eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionOrder.monotone;[exact bn|eapply transitive;[exact be|apply horizon]]. Defined.
Definition value G s:derives G (Le (B.price0 (x0 s)) (B.seed s)).
Proof.
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticShiftEnvelopes.input_envelope,ArithmeticDigitBounds.extend_left].
Defined.
Definition declaration G s:derives G (And (Le (invoke Scope [B.width0 (x0 s);code (B.width0 (x0 s))]) (sz s))
 (And (Le (ArithmeticScopePolynomialRecovery.capacity (sz s)) (Q.src_bound (target s)))
 (And (Le (ArithmeticRawNormalRecoverySyntax.limit (sz s)) (Q.src_bound (target s)))
 (Le (ArithmeticFusedDomainQuotation.capacity (B.price0 (x0 s))) (Q.src_bound (target s)))))).
Proof.
 pose proof (B.quotation G s) as row;apply and_intro.
 - apply ArithmeticScopeCarrier.field_limit;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact row]|].
   apply and_intro;[eapply transitive;[|exact row];eapply transitive;
       [apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|
     eapply transitive;[|exact row];eapply transitive;apply ArithmeticDigitBounds.extend_left].
Defined.
Definition expense h x:=expt h (B.price0 x) (B.price0 x).
Lemma expense_sub h x f:subst_term f (expense h x)=expense (subst_term f h) (subst_term f x).
Proof. unfold expense;rewrite ArithmeticOffsetShiftEnvelopes.exponent_subst,B.price_sub;reflexivity. Qed.
Local Opaque ArithmeticTermTowerBounds.height.
Lemma expense_height:ArithmeticTermTowerBounds.height (expense (Var 0) (Var 1))<=1706.
Proof. ltac2:(lazy_match! goal with [|-ArithmeticTermTowerBounds.height ?t <= _]=>
 let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in rewrite $p;ltac1:(lia) end). Qed.
Definition world_room G s v w Z root reach (ready:R.ready G s v w Z):
 derives G (W.room (W.Parameters (target s) root reach (B.price0 (x0 s)))).
Proof.
 pose proof (ArithmeticFusedFutureGuardedCompletion.ready G s v (R.price_eq ready) (R.bound_eq ready) (R.facts ready R.Started)) as orig.
 pose proof (ArithmeticFusedFutureWindow.prefix G s v (R.facts ready R.Started)) as mq.
 pose (x:=x0 s);pose (f:=fun i=>match i with 0=>duration s|_=>x end).
 assert (within:forall i,derives G (Le (f i) x)) by (intros [|i];[apply horizon|apply reflexive]).
 pose proof (ArithmeticTermTowerBounds.expression_bound (expense (Var 0) (Var 1)) G f x within) as h.
 rewrite expense_sub in h.
 assert (cap:derives G (Le (expense (duration s) x) (Q.src_bound (target s)))) by
 (eapply transitive;[exact h|eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,expense_height|exact (ArithmeticFusedGradedFunding.source_credit G s)]]).
 apply and_intro;[|eapply transitive;[exact cap|eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ mq)|]];
 eapply transitive;apply ArithmeticAdditionCancellation.extend_right].
 exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ orig))))).
Defined.
End ArithmeticFusedFramedPrices.
Print Assumptions ArithmeticFusedFramedPrices.declaration.
Print Assumptions ArithmeticFusedFramedPrices.world_room.
