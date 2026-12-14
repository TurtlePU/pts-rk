(** The existing destination observer funds repeated binder lookup recovery.
    Its rank-zero application component contains an unconditional fixed tower.
    Only the original physical data, arity, and horizon enter the price. *)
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
Set Default Proof Mode "Classic".
Module ArithmeticFusedGradedFunding.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation tower := ArithmeticTermTowerBounds.iterate.
Local Abbreviation height := ArithmeticTermTowerBounds.height.
Local Abbreviation floor := ArithmeticFusedFutureAnchor.floor.
Local Abbreviation cap := ArithmeticFusedBinderAllowance.cap.
Local Abbreviation num := ArithmeticFusedReentryCarrier.numerics.
Local Abbreviation resource := ArithmeticFusedReentryCarrier.target.
Local Abbreviation inside := ArithmeticFusedFutureObserverChoice.input.
Local Abbreviation high := ArithmeticFusedFutureObserverChoice.reentry.
Local Abbreviation small s := (ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Ltac field H := first [exact H | exact (and_left _ _ _ H) |
 let X := constr:(and_right _ _ _ H) in field X].
Definition seed s := Add (ArithmeticFusedPhysicalPrices.prefix_bound s)
 (Exp (ArithmeticOffsetShiftEnvelopes.exponent (duration s) (small s) (small s))).
Definition cost width horizon data arity price :=
 floor (cap (Add (ArithmeticFusedFutureObserverChoice.context_head width horizon data)
   (Exp (ArithmeticOffsetShiftEnvelopes.exponent horizon price price))) (Add arity horizon)).
Lemma cost_sub width horizon data arity price f :
 subst_term f (cost width horizon data arity price) =
 cost (subst_term f width) (subst_term f horizon) (subst_term f data)
 (subst_term f arity) (subst_term f price).
Proof. unfold cost,ArithmeticFusedFutureAnchor.floor; cbn [subst_term].
 rewrite ArithmeticContextLookupModelSyntax.completion_limit_subst,!ArithmeticFusedContextRecovery.capacity_subst,
 ArithmeticFusedBinderAllowance.cap_sub; cbn [subst_term].
 unfold ArithmeticFusedFutureObserverChoice.context_head; rewrite ArithmeticCallSyntax.invoke_subst,
 ArithmeticOffsetShiftEnvelopes.exponent_subst;reflexivity. Qed.

Local Opaque ArithmeticTermTowerBounds.height ArithmeticTermTowerBounds.iterate.
Lemma cost_height : height (cost (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)) = 189.
Proof. ltac2:(lazy_match! goal with [|-ArithmeticTermTowerBounds.height ?t = _]=>
 let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in exact $p end). Qed.

Definition price_bound G width horizon data arity price x
 (bw:derives G (Le width x)) (bh:derives G (Le horizon x)) (bd:derives G (Le data x))
 (ba:derives G (Le arity x)) (bp:derives G (Le price x)) :
 derives G (Le (cost width horizon data arity price) (tower 189 x)).
Proof.
 pose (f:=fun i:nat=>match i with 0=>width|1=>horizon|2=>data|3=>arity|_=>price end).
 assert (b:forall i,derives G (Le (f i) x)) by (intros [|[|[|[|i]]]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound
   (cost (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)) G f x b) as h.
 rewrite cost_sub,cost_height in h;exact h.
Defined.

Definition lookup_reserve G x : derives G (Le (tower 1706 x) (resource x)).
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
 eapply transitive with (t:=ArithmeticFusedZeroApplicationClosure.capacity N).
 - change (derives G (Le (tower 1706 x) (tower ArithmeticElementaryForwardSyntax.fixed_height a))).
   rewrite ArithmeticNeutralSquareHeights.forward;apply ArithmeticTermTowerBounds.monotone,base.
 - unfold ArithmeticFusedReentryCarrier.target;ArithmeticFusedZeroSelection.pick.
Defined.

Definition context_seed w h d p := Add (ArithmeticFusedFutureObserverChoice.context_head w h d)
 (Exp (ArithmeticOffsetShiftEnvelopes.exponent h p p)).
Lemma context_seed_sub w h d p f : subst_term f (context_seed w h d p) =
 context_seed (subst_term f w) (subst_term f h) (subst_term f d) (subst_term f p).
Proof. unfold context_seed,ArithmeticFusedFutureObserverChoice.context_head; cbn [subst_term].
 rewrite ArithmeticCallSyntax.invoke_subst,ArithmeticOffsetShiftEnvelopes.exponent_subst;reflexivity. Qed.
Definition declaration_cost w h d p := let k:=context_seed w h d p in
 Add (ArithmeticPolynomialWorkerScope.capacity k) (ArithmeticFusedDomainQuotation.small k).
Lemma declaration_cost_sub w h d p f : subst_term f (declaration_cost w h d p) =
 declaration_cost (subst_term f w) (subst_term f h) (subst_term f d) (subst_term f p).
Proof. unfold declaration_cost,ArithmeticFusedDomainQuotation.small;cbn [subst_term].
 rewrite ArithmeticPolynomialWorkerScope.capacity_subst,ArithmeticRawNormalRecoverySyntax.limit_subst,
 ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite !context_seed_sub;reflexivity. Qed.
Lemma declaration_height : height (declaration_cost (Var 0) (Var 1) (Var 2) (Var 3)) <= 1706.
Proof. ltac2:(lazy_match! goal with [|- ArithmeticTermTowerBounds.height ?t <= _] =>
 let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in rewrite $p;ltac1:(lia) end). Qed.

Section Physical.
Variables (G:list formula) (s:setup) (v:frame) (w Z:term)
 (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z).
Let d:=ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s).
Let i:=inside (origin s) (worker s) (width s) (bound s) (price s).
Let x:=high (origin s) (worker s) (width s) (bound s) (price s) (duration s) d.
Let started:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Started.
Let incl:derives G (Le i x):=ArithmeticFusedReentryCarrier.input G _ _ _ _ _.
Let dh:derives G (Le (duration s) x):=ArithmeticFusedReentryCarrier.depth G _ _ _ _ _.
Let data_in:derives G (Le d x):=ArithmeticFusedReentryCarrier.data G _ _ _ _ _.
Definition width_in:derives G (Le (width s) x).
Proof. eapply transitive;[|exact incl];unfold i,ArithmeticFusedFutureObserverChoice.input;ArithmeticFusedZeroSelection.pick. Defined.
Definition bound_in:derives G (Le (bound s) x).
Proof. eapply transitive;[|exact incl];unfold i,ArithmeticFusedFutureObserverChoice.input;ArithmeticFusedZeroSelection.pick. Defined.
Definition small_in:derives G (Le (small s) x).
Proof. eapply transitive;[exact (ArithmeticFusedPhysicalPrices.allowance_price G s v w Z ready)|].
 eapply transitive;[|exact incl];unfold i,ArithmeticFusedFutureObserverChoice.input;ArithmeticFusedZeroSelection.pick. Defined.
Definition arity_in:derives G (Le (arity v) x).
Proof.
 pose proof (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.TimeRoom) as time.
 assert (curr:derives G (ArithmeticCheckerFacts.fact (src_normal s)
   (Succ (ArithmeticFusedFutureBinderChoice.source (origin s)))
   (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [arity v;domain v])) by (field started).
 eapply transitive;[|exact dh]. eapply transitive;[apply ArithmeticDiscreteOrder.reflects;
 exact (ArithmeticCheckerFacts.field_bound G _ _ _ [arity v;domain v] 0 curr)|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact time].
Defined.
Definition source_credit : derives G (Le (tower 1706 x) (ArithmeticTypingOffsetParameters.src_bound (target s))).
Proof. eapply transitive;[apply lookup_reserve|apply ArithmeticFusedFutureObserverChoice.reentry_input]. Defined.
Definition at_stage g (bg:derives G (Le g x)) :
 derives G (ArithmeticFusedGradedLookup.room (target s) (seed s) (Add g (duration s))).
Proof.
 change (derives G (Le (cost (width s) (duration s) d g (small s))
    (ArithmeticTypingOffsetParameters.scope_bound (target s)))).
 eapply transitive with (t:=tower 189 x);[exact (price_bound G _ _ _ _ _ x width_in dh data_in bg small_in)|].
 eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 189 1706);lia|].
 eapply transitive;[exact source_credit|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _
   (ArithmeticFusedFutureWindow.prefix G s v started))].
Defined.
Definition room := at_stage (arity v) arity_in.
Definition maximum := at_stage (bound s) bound_in.

Definition declaration_room : derives G (And
 (Le (ArithmeticScopePolynomialRecovery.capacity
      (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Scope [seed s;seed s]))
     (ArithmeticTypingOffsetParameters.src_bound (target s)))
 (Le (ArithmeticRawNormalRecoverySyntax.limit
      (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Scope [seed s;seed s]))
     (ArithmeticTypingOffsetParameters.src_bound (target s)))).
Proof.
 pose (f:=fun j:nat=>match j with 0=>width s|1=>duration s|2=>d|_=>small s end).
 assert (b:forall j,derives G (Le (f j) x)) by (intros [|[|[|j]]];first [exact width_in|exact dh|exact data_in|exact small_in]).
 pose proof (ArithmeticTermTowerBounds.expression_bound (declaration_cost (Var 0) (Var 1) (Var 2) (Var 3)) G f x b) as p.
 rewrite declaration_cost_sub in p.
 assert (paid:derives G (Le (declaration_cost (width s) (duration s) d (small s))
   (ArithmeticTypingOffsetParameters.src_bound (target s)))).
 { eapply transitive;[exact p|]. eapply transitive;[exact (ArithmeticTermTowerBounds.height_monotone _ _
   declaration_height G x)|exact source_credit]. }
 apply and_intro; eapply transitive;[|exact paid| |exact paid];
 [apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Defined.
End Physical.
End ArithmeticFusedGradedFunding.
Print Assumptions ArithmeticFusedGradedFunding.cost_height.
Print Assumptions ArithmeticFusedGradedFunding.lookup_reserve.
Print Assumptions ArithmeticFusedGradedFunding.room.
Print Assumptions ArithmeticFusedGradedFunding.maximum.
Print Assumptions ArithmeticFusedGradedFunding.declaration_room.
