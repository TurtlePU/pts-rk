(** The actual rank-one child frame retains the captured source environment
    and admits the earlier row for its body or codomain at the prepaid grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryProgram ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilyChild
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureBinderReturn ArithmeticFusedFutureTypedBinder
 ArithmeticFusedFutureMemoryBinder ArithmeticFusedFutureSourceMemory ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureLiftedReplay
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedQuotation ArithmeticFusedFutureWindow ArithmeticFusedEnvironmentWidth
 ArithmeticFusedGradedFamily ArithmeticFusedMemoryFamily ArithmeticFusedIndexedMemoryFamily ArithmeticFusedIndexedMemoryResult
 ArithmeticFusedCapturedNumerics ArithmeticFusedFutureFamilyBounds ArithmeticFusedGradedLookup ArithmeticFusedFramedFunding ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudgetBinder
 ArithmeticFusedPrepaidBudget ArithmeticFusedPhysicalPrices ArithmeticFusedRankOneReplaceBound ArithmeticFusedAnnotationStart
 ArithmeticFusedFramedGrade ArithmeticFusedFutureTypingDepth ArithmeticTypingOffsetCarrier ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedOuterBinderFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation one:=(Succ Zero). Local Abbreviation ext:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed.
Local Abbreviation state:=ArithmeticFusedGradedLookup.state. Local Abbreviation mem:=ArithmeticFusedFutureSourceMemory.memory.
Local Abbreviation absolute:=ArithmeticFusedPrepaidBudgetScale.absolute.
Local Abbreviation family s v w z seed0 g O:=(ArithmeticFusedMemoryFamily.Family (ArithmeticFusedGradedFamily.Family
 (ArithmeticFusedFutureFamilyInstance.family s (source_depth v) (target_depth v) w (remaining v) z) seed0 g) O).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let H:=constr:(and_right _ _ _ h) in field H].
Section Child.
Context (G:list formula) (s:setup) (v:frame) (w Z:term) (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z).
Let old:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Started.
Let mo:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.OriginModel.
Definition extend O g A r Y V
 (current:derives G (state (target s) (seed s) (absolute O g) (depth v) (context v)))
 (outer:derives G (Le g (ArithmeticFusedCapturedNumerics.carrier s)))
 (observer:derives G (Le (normal_bound O) (ArithmeticFusedCapturedNumerics.carrier s)))
 (typed:derives G (typing (classifier s) (arity v) (domain v) A (sort r)))
 (joined:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) A (sort r) Y V)):
 derives G (state (target s) (seed s) (Succ (absolute O g)) (Succ (depth v)) (ext (context v) Y)).
Proof.
 pose proof (ArithmeticFusedFutureWindow.prefix G s v old) as mq.
 eapply ArithmeticFusedGradedLookup.extend;[exact mq| |exact current| |].
 - eapply ArithmeticFusedGradedLookup.room_at;[apply ArithmeticAdditionCancellation.extend_right|
   exact (ArithmeticFusedFramedGrade.paid G s O g mq observer outer)].
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   eapply transitive;[|exact (ArithmeticFusedPhysicalPrices.allowance_prefix G s v w Z ready)].
   eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
   apply ArithmeticFusedRankOneReplaceBound.bound with (1:=ArithmeticFusedAnnotationStart.input G s v w Z A r Y V ready typed joined).
 - eapply ArithmeticTypingOffsetCarrier.normal_subject;[exact mq|].
   exact (ArithmeticFusedFutureGuardedQuotation.low_normal G s v A (sort r) Y V old
    ltac:(field (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Profile)) joined).
Defined.
Variables (O:parameters) (A r Y V H0 t U seed0 g:term) (q:nat->term).
Let child:=ArithmeticFusedFutureBinderReturn.setup s v q.
Let after:=ArithmeticFusedFutureBinderReturn.frame s v A Y H0 (remaining v) (insertion v).
Let a:=ArithmeticFusedFutureFamilyInstance.coordinates (physical child) after.
Context (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v q)))
 (joint:derives G (ArithmeticFusedFutureTypedBinder.joint s v A Y q))
 (shift:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v A Y q H0))
 (typed:derives G (typing (origin s) (Succ (arity v)) (ext (domain v) A) t U))
 (joined:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) A (sort r) Y V))
 (memory:derives G (mem O s v)).
Local Abbreviation known:=ArithmeticFusedFutureFamilyContext.facts.
Definition retained:derives G (mem O child after).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s)
   (ArithmeticWorkerConstructionSetup.source (worker s)) (bound s) (arity v) (domain v) (depth v) (env v))) by (field old).
 pose proof (ArithmeticFusedFutureSourceNormality.original G s v _ _ mo old typed) as ty.
 eapply (ArithmeticFusedFutureMemoryBinder.returned G O s v A Y H0 (remaining v) (insertion v) q);
 [exact mo|exact old| |exact fresh| |exact (and_left _ _ _ shift)|exact memory].
 - rewrite (ArithmeticFusedFutureFamilyContext.clock_eq ready).
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   exact (ArithmeticFusedFutureTypedBinder.next_space G s v A t U (remaining v) old ty (known ready ArithmeticFusedFutureFamilyContext.TimeRoom)).
 - eapply (ArithmeticTypedDestinationCarriers.worker G (ArithmeticWorkerConstructionSetup.source (worker s)) (physical s) ArithmeticHereditaryProgram.Replace);
   [field (and_left _ _ _ rr)|field (and_left _ _ _ rr)|field (and_left _ _ _ rr)|field (and_left _ _ _ rr)|field (and_left _ _ _ (and_right _ _ _ joined))].
Defined.
Definition query
 (tables:forall i,i<4->derives G (Le (q i) (ArithmeticFusedFutureTypedBinder.reserve s)))
 (root:derives G (state (target s) seed0 g (Succ (depth v)) (ext (context v) Y)))
 (ih:derives G (ArithmeticFusedIndexedMemoryFamily.spec (family s v w Z seed0 g O) (Succ (arity v)) (ext (domain v) A) t U))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (Succ (arity v)) t)):
 derives G (ArithmeticFusedIndexedMemoryResult.result O (source child) (tick after) (local child after)
  (ArithmeticFusedFutureGuardedFrame.worlds child after) (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed0 g t U).
Proof.
 pose (data:=ArithmeticFusedFutureFamilyChild.state G s v w Z A Y H0 t U q
   (ArithmeticFusedFutureFamilyContext.width_eq ready) (ArithmeticFusedFutureFamilyContext.bound_eq ready)
   (ArithmeticFusedFutureFamilyContext.clock_eq ready) mo (known ready ArithmeticFusedFutureFamilyContext.Funding) old
   (known ready ArithmeticFusedFutureFamilyContext.Profile) (known ready ArithmeticFusedFutureFamilyContext.SourceFloor)
   fresh joint shift (known ready ArithmeticFusedFutureFamilyContext.TimeRoom) typed (known ready ArithmeticFusedFutureFamilyContext.Window)).
 eapply (ArithmeticFusedIndexedMemoryFamily.use G (family s v w Z seed0 g O) a (arity after) (domain after) t U);[|exact ih| |exact nf].
 - eapply (ArithmeticFusedFutureFamilyBounds.fields _ _ _ _ _ data);
   [field (known ready ArithmeticFusedFutureFamilyContext.Capacities)|field (known ready ArithmeticFusedFutureFamilyContext.Capacities)|
   field (known ready ArithmeticFusedFutureFamilyContext.Capacities)|field (known ready ArithmeticFusedFutureFamilyContext.Capacities)| | |].
   + intros [|[|[|[|i]]]] hi;try lia; (eapply transitive with (t:=ArithmeticFusedFutureTypedBinder.reserve s);[|field (known ready ArithmeticFusedFutureFamilyContext.Capacities)]);apply tables;lia.
   + eapply transitive;[exact (ArithmeticFusedFutureFamilyBounds.local_data _ _ _ _ _ data)|field (known ready ArithmeticFusedFutureFamilyContext.Capacities)].
   + exact (ArithmeticFusedFutureFamilyContext.fields ready 15 ltac:(lia)).
 - apply and_intro;[apply and_intro;[exact data|exact root]|].
   change (derives G (ArithmeticFusedMemoryFamily.memory (family child after w Z seed0 g O) a (arity after) (domain after))).
   unfold a;rewrite ArithmeticFusedMemoryFamily.memory_at,ArithmeticFusedFutureFamilyInstance.coordinates_setup,
     ArithmeticFusedFutureFamilyInstance.coordinates_frame.
   + exact retained.
   + unfold after;cbn;rewrite (ArithmeticFusedFutureFamilyContext.clock_eq ready);reflexivity.
Defined.
End Child.
End ArithmeticFusedOuterBinderFrame.
Print Assumptions ArithmeticFusedOuterBinderFrame.extend.
Print Assumptions ArithmeticFusedOuterBinderFrame.query.
