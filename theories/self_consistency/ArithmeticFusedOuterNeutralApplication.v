(** The compact worker computes a neutral parent from the two actual child
    calls. Its preallocated reset budget pays for both constructor heads. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDiscreteOrder
 ArithmeticDigitBounds ArithmeticParallelPassBudget ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax
 ArithmeticJointApplicationBounds ArithmeticWorkerConstructionSetup ArithmeticUniformRawReplacement
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureLiftedReplay
 ArithmeticFusedFutureMapChoice ArithmeticFusedFutureSourceReserve ArithmeticFusedZeroSelection ArithmeticFusedRankOneReplaySyntax
 ArithmeticFusedRankOneResetReplay ArithmeticFusedZeroReplayReserve ArithmeticFusedZeroHead ArithmeticFusedZeroApplication
 ArithmeticFusedAtomicAppendBudget ArithmeticFusedEnvironmentWidth ArithmeticFusedCapturedNumerics
 ArithmeticFusedIndexedNestedNeutralSupply ArithmeticFusedIndexedNestedNeutralApplication ArithmeticFusedOuterNeutralJoint
 ArithmeticFusedOuterBinderPrices ArithmeticFusedIndexedApplicationInputs ArithmeticFusedIndexedApplicationBudget
 ArithmeticFusedFutureGuardedFrame ArithmeticTypingOffsetParameters ArithmeticFusedIndexedMemoryResult
 ArithmeticFusedFramedFunding ArithmeticFusedPrepaidBudgetScale.
Module ArithmeticFusedOuterNeutralApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation app:=(binary TApp). Local Abbreviation sort:=(unary TSort).
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation rr s v t x:=(replaced (K s) (Succ Zero) (depth v) (env v) t x).
Local Abbreviation carrier:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation core s:=(ArithmeticTypingOffsetParameters.src_bound (target s)).
Local Abbreviation num s a i:=(fact (ArithmeticTypingOffsetParameters.src_original (target s)) (Succ (core s)) Natural [a;i]).
Local Abbreviation value m:=(ArithmeticFusedRankOneResetReplay.value (ArithmeticFusedRankOneReplaySyntax.sibling m)).
Local Abbreviation allowance s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].

Definition allowance_value G m:derives G (Le (ArithmeticFusedEnvironmentWidth.limit m) (value m)).
Proof.
 eapply transitive with (t:=ArithmeticFusedRankOneReplaySyntax.sibling m).
 - pose proof (ArithmeticParallelPassBudget.expression_monotone (ArithmeticFusedEnvironmentWidth.limit (Var 0)) G
    (fun _=>m) (fun _=>ArithmeticFusedRankOneReplaySyntax.visible m)
    (fun _=>ArithmeticFusedAtomicAppendBudget.visible G m)) as h.
   rewrite !ArithmeticFusedEnvironmentWidth.limit_sub in h;exact h.
 - eapply transitive;[|apply ArithmeticFusedAtomicAppendBudget.input_size].
   unfold ArithmeticFusedRankOneResetReplay.width;ArithmeticFusedZeroSelection.pick.
Defined.

Section Physical.
Context (G:list formula) (s:setup) (v:frame) (w z:term) (ready:ArithmeticFusedFutureFamilyContext.ready G s v w z)
 (a p:nat->term) (req:derives G (ArithmeticFusedIndexedNestedNeutralSupply.data s v a p)).
Let st:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Started.
Let calls:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
 (bound s) (arity v) (domain v) (depth v) (env v)):=ltac:(field st).
Let mk:=ArithmeticFusedCapturedNumerics.worker_conditions G s v st.
Let en:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (depth v) (env v)):=
 ltac:(field (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Profile)).
Let m:=bound s.
Let M:=value m.
Let small:forall t,derives G (Le t m)->derives G (Le t M).
Proof. intros t h;eapply transitive;[exact h|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply allowance_value]]. Defined.
Let bn:derives G (Le (depth v) M):=small (depth v) ltac:(field calls).
Let be:derives G (Le (env v) M):=small (env v) ltac:(field calls).
Let one:derives G (Le (Succ Zero) M).
Proof. eapply transitive;[|apply ArithmeticFusedAtomicAppendBudget.input_size].
 eapply transitive with (t:=Succ (ArithmeticFusedRankOneReplaySyntax.sibling m));[apply ArithmeticSuccessorDeductions.successor_monotone,zero|].
 unfold ArithmeticFusedRankOneResetReplay.width;ArithmeticFusedZeroSelection.pick. Defined.
Let room:derives G (Le (ArithmeticJointApplicationBounds.limit M) (worker_bound (K s))).
Proof. eapply transitive;[|field (and_left _ _ _ calls)].
 eapply transitive;[|apply ArithmeticFusedZeroReplayReserve.reset_component].
 unfold ArithmeticFusedRankOneResetReplay.cost;ArithmeticFusedZeroSelection.pick. Defined.
Let subjects:forall t A,derives G (typing (origin s) (arity v) (domain v) t A)->derives G (Le t M).
Proof.
 intros t A ty;apply small;eapply transitive;
 [apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [arity v;domain v;t;A] 2 ty)|].
 eapply transitive;[apply ArithmeticFusedFutureSourceReserve.normal|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[exact (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.TimeRoom)|].
 unfold m;rewrite (ArithmeticFusedFutureFamilyContext.bound_eq ready);eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
 unfold ArithmeticFusedFutureMapChoice.visible;ArithmeticFusedZeroSelection.pick.
Defined.
Context (fn:term) (rf:derives G (rr s v (p 2) fn)) (nl:derives G (Not (lambda fn)))
 (bf:derives G (Le fn (allowance s))) (bu:derives G (Le (p 18) (allowance s))).
Definition compute:derives G (rr s v (app (p 2)(p 3)) (app fn (p 18))).
Proof.
 pose proof (transitive _ _ _ _ bf (allowance_value G m)) as hf.
 pose proof (transitive _ _ _ _ bu (allowance_value G m)) as hu.
 pose proof (ArithmeticJointApplicationBounds.node_bound _ M _ _ hf hu) as result.
 pose proof (ArithmeticHereditaryNormal.replace_normal _ (K s) _ _ _ _ _ mk rf en) as nf.
 pose proof (ArithmeticFusedZeroApplication.normal_nonlambda _ (K s) _ _ mk nf nl) as atomic.
 pose proof (ArithmeticFusedZeroHead.from_head _ (K s) (Succ Zero) (depth v) fn (p 18) mk atomic
  (transitive _ _ _ _ (ArithmeticJointApplicationBounds.apply_bound _ M _ _ _ _ _ one bn hf hu result) room)) as out.
 eapply (ArithmeticHereditaryConstructors.replace_application G _ _ _ _ (Succ Zero) (depth v) (env v)
  (p 2) (p 3) fn (p 18));[exact (worker_model _ _ mk)|exact rf|field req|exact out|].
 eapply transitive;[|exact room]. apply ArithmeticJointApplicationBounds.replace_bound;
 [exact one|exact bn|exact be|eapply subjects;field req|eapply subjects;field req|exact result].
Defined.

Context (O:parameters) (g:term)
 (replay:derives G (Le (ArithmeticFusedIndexedApplicationBudget.reserve (carrier s)) (core s)))
 (bg:derives G (Le g (carrier s))) (bo:derives G (Le (normal_bound O) (carrier s)))
 (na:derives G (num s (p 9)(p 10))) (ba:derives G (Le (sort (p 9)) (core s)))
 (nb:derives G (num s (p 11)(p 12))) (bb:derives G (Le (sort (p 11)) (core s)))
 (children:derives G (ArithmeticFusedIndexedApplicationInputs.children (ArithmeticFusedOuterBinderPrices.world s v)
  (ArithmeticFusedIndexedNestedNeutralApplication.terms O s v g fn p))).
Definition point:derives G (ArithmeticFusedIndexedMemoryResult.point O (source s) (tick v) (local s v)
 (ArithmeticFusedFutureGuardedFrame.worlds s v) (ArithmeticFusedFramedFunding.seed s)
 (ArithmeticFusedPrepaidBudgetScale.absolute O g) (app (p 2)(p 3)) (p 6) (app fn (p 18)) (p 19)).
Proof.
 apply (ArithmeticFusedIndexedNestedNeutralApplication.point G O s v w z g fn p a ready replay bg bo na ba nb bb req children).
 apply (ArithmeticFusedOuterNeutralJoint.join G s v w z ready _ _ _ _ (ArithmeticFusedFramedFunding.seed s) (ArithmeticFusedPrepaidBudgetScale.absolute O g)).
 - exact compute.
 - field req.
 - eapply (ArithmeticFusedOuterBinderPrices.to_physical G s v w z ready).
   exact (ArithmeticFusedIndexedNestedNeutralApplication.validity G O s v w z g fn p a ready replay bg bo na ba nb bb req children).
 - apply imp_intro,imp_intro,false_elim;eapply imp_elim;
   [do 2 apply under;apply ArithmeticFusedIndexedNestedNeutralApplication.rigid|apply here].
Defined.
End Physical.
End ArithmeticFusedOuterNeutralApplication.
Print Assumptions ArithmeticFusedOuterNeutralApplication.compute.
Print Assumptions ArithmeticFusedOuterNeutralApplication.point.
