(** Compare the original observer allocation with the uniform counted-readback cost. *)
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
 ArithmeticFusedFutureAnchor ArithmeticFusedBinderAllowance ArithmeticFusedGradedLookup.
From PTSrk.SelfConsistency Require Import ArithmeticFusedIndexedApplicationSquare ArithmeticFusedIndexedApplicationBudget ArithmeticFusedFramedFunding ArithmeticExponentLaws ArithmeticFixedStandardReadback ArithmeticScopePolynomialRecovery ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroBinderRoom ArithmeticFusedZeroApplicationRoom ArithmeticSupportedEnvironmentFrame ArithmeticSupportedLiftActions ArithmeticSuccessorDeductions ArithmeticGuardedPriceActions ArithmeticFusedCapturedNumerics ArithmeticFusedGradedFunding.
Set Default Proof Mode "Classic".
Module ArithmeticFusedIndexedApplicationLegacy.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation tower:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation H:=ArithmeticTermTowerBounds.height.
Local Abbreviation T:=ArithmeticFusedReentryCarrier.terminal.
Local Abbreviation cap x:=(ArithmeticFusedZeroApplicationClosure.capacity (ArithmeticFusedReentryCarrier.model x)).
Local Abbreviation pick:=ArithmeticFusedZeroSelection.sum.
Definition reserve G x : derives G (Le (tower 1706 x) (cap x)).
Proof.
 pose (N:=ArithmeticFusedReentryCarrier.model x).
 pose (f:=fun _:nat=>Zero).
 pose (a:=Add (ArithmeticElementaryNormalTypeNaturality.target N f)
             (ArithmeticElementaryNormalTypeNaturality.count N)).
 assert (first:derives G (Le x (ArithmeticFusedReentryCarrier.terminal x))).
 { eapply transitive;[exact (ArithmeticAdditionCancellation.extend_right G x x)|].
   unfold ArithmeticFusedReentryCarrier.terminal;ArithmeticFusedZeroSelection.pick. }
 assert (rd:derives G (Le x (ArithmeticElementaryNormalTypeNaturality.read_size N))).
 { eapply transitive;[exact first|]. eapply transitive;[apply ArithmeticTypedModelSyntax.normal_cover|
   exact (ArithmeticElementaryNormalTypeNaturality.read_cover G N)]. }
 assert (base:derives G (Le x a)).
 { eapply transitive;[exact rd|]. unfold a; eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
   unfold ArithmeticElementaryNormalTypeNaturality.count,ArithmeticElementaryReadbackNaturality.normal,
    ArithmeticJointReadbackExport.normal,ArithmeticJointReadbackExport.template;
   apply ArithmeticJointReadbackInitialSetup.normal_cover. }
 change (derives G (Le (tower 1706 x) (tower ArithmeticElementaryForwardSyntax.fixed_height a))).
   rewrite ArithmeticNeutralSquareHeights.forward;apply ArithmeticTermTowerBounds.monotone,base.
Defined.
(** The former exact observer input, with its one capacity occurrence made explicit. *)
Definition before w h D I x c:=Add I (Add (Add
 (ArithmeticFusedFutureAnchor.floor (ArithmeticFusedFutureObserverChoice.context_head w h D))
 (ArithmeticScopePolynomialRecovery.capacity (ArithmeticFusedFutureObserverChoice.scope_head w h D)))
 (pick [ArithmeticTypedModelSyntax.syntax_limit (T x);ArithmeticTypedModelSyntax.normal_limit (T x);
 ArithmeticFusedZeroBinderRoom.normal x x;ArithmeticFusedZeroApplicationRoom.normal (Add x x);c;
 ArithmeticPolynomialWorkerScope.capacity x;ArithmeticFusedDomainQuotation.capacity x;
 ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Wf [x;x];ArithmeticSupportedEnvironmentFrame.typing_limit x x x])).
Lemma before_sub w h D I x c f:subst_term f (before w h D I x c)=before
 (subst_term f w) (subst_term f h) (subst_term f D) (subst_term f I) (subst_term f x) (subst_term f c).
Proof.
 unfold before,pick,ArithmeticFusedFutureAnchor.floor,ArithmeticFusedFutureObserverChoice.context_head,ArithmeticFusedFutureObserverChoice.scope_head;
 cbn [fold_right subst_term];rewrite ArithmeticContextLookupModelSyntax.completion_limit_subst,!ArithmeticFusedContextRecovery.capacity_subst,
 !ArithmeticCallSyntax.invoke_subst,ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticTypedModelSyntax.syntax_limit_subst,
 ArithmeticTypedModelSyntax.normal_limit_subst,ArithmeticFusedReentryCarrier.terminal_sub,ArithmeticGuardedPriceActions.fused_zero_frame_leaves_binder_normal_subst,
 ArithmeticGuardedPriceActions.fused_zero_frame_leaves_app_normal_subst,ArithmeticPolynomialWorkerScope.capacity_subst,ArithmeticGuardedPriceActions.fused_domain_quotation_capacity_subst;
 unfold ArithmeticSupportedEnvironmentFrame.typing_limit,ArithmeticNormalizedProgram.query;rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity.
Qed.
Local Opaque ArithmeticTermTowerBounds.height ArithmeticTermTowerBounds.iterate.
Lemma height:H (before (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5))<=551.
Proof. ltac2:(lazy_match! goal with [|-ArithmeticTermTowerBounds.height ?t <= _]=>let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in rewrite $p;ltac1:(lia) end). Qed.
Definition gap G w h D I x (hw:derives G (Le w x)) (hh:derives G (Le h x)) (hd:derives G (Le D x)) (hi:derives G (Le I x)):
 derives G (Le (Succ (before w h D I x (cap x))) (tower ArithmeticFixedStandardReadback.fixed_height (ArithmeticFusedIndexedApplicationSquare.width (ArithmeticFusedFramedFunding.price0 x) (cap x)))).
Proof.
 pose (f:=fun k=>match k with 0=>w|1=>h|2=>D|3=>I|4=>x|_=>cap x end).
 assert (xc:derives G (Le x (cap x))) by (eapply transitive;[apply ArithmeticTermTowerBounds.increasing|apply reserve]).
 assert (ok:forall k,derives G (Le (f k) (cap x))) by (intros [|[|[|[|[|k]]]]];cbn [f];first [exact xc|apply reflexive|eapply transitive;[eassumption|exact xc]]).
 pose proof (ArithmeticTermTowerBounds.expression_bound (before (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)) G f (cap x) ok) as b.
 rewrite before_sub in b.
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;eapply transitive;[exact b|apply ArithmeticTermTowerBounds.height_monotone,height]|].
 rewrite ArithmeticProjectedBinderHeight.readback_cost;eapply transitive;[apply ArithmeticExponentLaws.lower|].
 change (derives G (Le (tower 552 (cap x)) (tower 552 (ArithmeticFusedIndexedApplicationSquare.width (ArithmeticFusedFramedFunding.price0 x) (cap x))))).
 apply ArithmeticTermTowerBounds.monotone,ArithmeticFusedIndexedApplicationSquare.cost_price.
Defined.
Definition original_input s c:=let x:=ArithmeticFusedCapturedNumerics.carrier s in
 let O:=ArithmeticFusedFutureFrameEntries.origin s in let W:=ArithmeticFusedFutureFrameEntries.worker s in
 let w:=ArithmeticFusedFutureFrameEntries.width s in let h:=ArithmeticFusedFutureFrameEntries.duration s in
 let D:=ArithmeticFusedFutureBinderChoice.data W (ArithmeticFusedFutureFrameEntries.original_ctx s) (ArithmeticFusedFutureFrameEntries.original_target s) h in
 before w h D (ArithmeticFusedFutureObserverChoice.input O W w (ArithmeticFusedFutureFrameEntries.bound s) (ArithmeticFusedFutureFrameEntries.price s)) x c.
Definition physical G s (x:=ArithmeticFusedCapturedNumerics.carrier s):derives G
 (Le (Succ (original_input s (cap x))) (tower ArithmeticFixedStandardReadback.fixed_height
 (ArithmeticFusedIndexedApplicationSquare.width (ArithmeticFusedFramedFunding.price0 x) (cap x)))).
Proof. eapply gap;[apply ArithmeticFusedGradedFunding.width_in|apply ArithmeticFusedReentryCarrier.depth|apply ArithmeticFusedReentryCarrier.data|apply ArithmeticFusedReentryCarrier.input]. Defined.
End ArithmeticFusedIndexedApplicationLegacy.
Print Assumptions ArithmeticFusedIndexedApplicationLegacy.physical.
