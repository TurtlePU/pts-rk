(** A computed inner application supplies its augmented captured origin directly from its strict outer row. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedIndexedMemoryWindow ArithmeticFusedIndexedMemoryNamed ArithmeticFusedIndexedMemoryResult ArithmeticFusedIndexedMemoryFamily ArithmeticFusedPrepaidBudgetRule ArithmeticFusedCapturedSlotOriginCall ArithmeticFusedGradedCaptureBody ArithmeticFusedZeroSelection ArithmeticOffsetIdentityBudget ArithmeticFusedMemoryCall ArithmeticFusedCapturedActivation.
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedFutureComputedEntry ArithmeticFusedCapturedPrefix ArithmeticFusedResidualResult ArithmeticFusedIndexedNestedOperands StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow
 ArithmeticFusedPrepaidBudgetNamed ArithmeticFusedPrepaidBudgetWindow ArithmeticFusedPrepaidBudgetInputs
 ArithmeticFusedPrepaidBudgetDomain ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudget
 ArithmeticFusedMemoryPremise ArithmeticFusedMemorySource ArithmeticFusedFutureSourceMemory ArithmeticFusedFutureFamilyBinder
 ArithmeticFusedGradedFunding ArithmeticFusedGradedLookup ArithmeticFusedMemoryHorizon ArithmeticFusedSourceRange ArithmeticFusedApplicationRange
 ArithmeticFusedCapturedNumerics ArithmeticFusedFutureGuardedFrame ArithmeticFusedEnvironmentWidth ArithmeticFusedPathBudget
 ArithmeticFusedMemoryActivation ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureTypingDepth
 ArithmeticTypingRowDescent ArithmeticPositiveMonotonicity ArithmeticModelCarrier ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticFusedBinderAssembly ArithmeticTypedProductGrades ArithmeticFusedFutureGuardedCompletion ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedIndexedNestedStrict.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module I:=ArithmeticFusedPrepaidBudgetInputs.ArithmeticFusedPrepaidBudgetInputs.
Module P:=ArithmeticFusedMemoryPremise.ArithmeticFusedMemoryPremise.
Module W:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Local Abbreviation row O L k D t A:=(ArithmeticCheckerFacts.fact L (R.carrier O) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;D;t;A]).
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation seed:=ArithmeticFusedGradedFunding.seed.
Local Abbreviation app:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation nf:=ArithmeticFusedFutureFamilyBinder.normal.
Local Abbreviation rr s v t u:=(replaced (ArithmeticWorkerConstructionSetup.source (worker s)) (Succ Zero) (depth v) (env v) t u).
Local Abbreviation row_result O s v seed0 high t A:=(ArithmeticFusedIndexedMemoryResult.result O (source s) (tick v) (local s v)
 (ArithmeticFusedFutureGuardedFrame.worlds s v) (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed0 high t A).
Definition from_strict G O s v w Z seed0 high f arg Dom Cod a av b bv fn X Y u
 (ready:C.ready G s v w Z) (model:derives G (conditions O)) (old_width:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (identity_room:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s))) (paid:derives G (Le (W.stride O) (remaining v)))
 (old:derives G (typing (origin s) (arity v) (domain v) f (pi Dom Cod)))
 (arg_old:derives G (typing (origin s) (arity v) (domain v) arg Dom))
 (dom_old:derives G (typing (origin s) (arity v) (domain v) Dom (sort a)))
 (cod_old:derives G (typing (origin s) (Succ (arity v)) (ext (domain v) Dom) Cod (sort b)))
 (ga:derives G (grd (origin s) a av)) (gb:derives G (grd (origin s) b bv))
 (normal_app:derives G (nf s (arity v) (app f arg))) (head:derives G (lambda fn))
 (sf:derives G (rr s v f fn)) (tf:derives G (rr s v (pi Dom Cod) (pi X Y)))
 (sa:derives G (rr s v arg u)) (tx:derives G (rr s v Dom X))
 (sfamily:derives G (row_result O s v seed0 high f (pi Dom Cod))) (afamily:derives G (row_result O s v seed0 high arg Dom))
 (dfamily:derives G (row_result O s v seed0 high Dom (sort a))) (goal:formula)
 (continue:ArithmeticFusedMemoryCall.inputs G O s v X Y u->
  derives G (ArithmeticFusedResidualResult.point (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v) seed0 high arg Dom u X)->
  derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) f (pi Dom Cod) fn (pi X Y))->
  derives G (ArithmeticFusedCapturedSlotOriginReturn.origin O (ArithmeticWorkerConstructionSetup.source (worker s)) (interpretation s)
   (source s) (ArithmeticFusedCapturedPrefix.target s v) (ArithmeticFusedFutureGuardedFrame.worlds s v) (bound s) (tick v) seed0 high
   (depth v) (context v) fn (pi X Y))->derives G goal):derives G goal.
Proof.
 pose (st:=C.facts ready C.Started). pose (mo:=C.facts ready C.OriginModel).
 pose (fn_ty:=ArithmeticFusedPrepaidBudgetRule.typed G s v w Z _ _ _ _ ready old).
 pose (arg_ty:=ArithmeticFusedPrepaidBudgetRule.typed G s v w Z _ _ _ _ ready arg_old).
 pose (npi:=ArithmeticFusedFutureSourceNormality.classifier G s v _ _ _ _ mo st old).
 pose (nd:=and_left _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v false (arity v) Dom Cod st npi)).
 pose (at_g:=ArithmeticFusedPrepaidBudgetRule.number G s v w Z a av ready ga). pose (bt_g:=ArithmeticFusedPrepaidBudgetRule.number G s v w Z b bv ready gb).
 pose (mk:=ArithmeticFusedCapturedNumerics.worker_conditions G s v st).
 pose (named:=ArithmeticFusedIndexedMemoryNamed.named G O (source s) (tick v) (local s v)
   (ArithmeticFusedFutureGuardedFrame.worlds s v) (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed0 high).
 pose (fp:=named f (pi Dom Cod) fn (pi X Y) mk sf tf sfamily).
 pose (ap:=named arg Dom u X mk sa tx afamily).
 pose (function:=and_left _ _ _ fp).
 pose (ranks:=ArithmeticFusedMemoryActivation.source_ranks G O s v w _ ready seed0 high f Dom Cod fn (pi X Y) arg a av b bv
  function normal_app head (ArithmeticFusedFutureTypingDepth.original_fact G s v _ _ st nd)
  (ArithmeticFusedPrepaidBudgetRule.typed G s v w Z _ _ _ _ ready dom_old)
  (ArithmeticFusedPrepaidBudgetRule.typed G s v w Z _ _ _ _ ready cod_old) at_g bt_g).

 assert (zero:derives G (classified (interpretation s) Zero (depth v) (context v) X)).
 { eapply (ArithmeticTypedEnvironment.class_intro G (interpretation s) Zero (depth v) (context v) X a av).
   - exact (ArithmeticFusedMemoryActivation.source_fact G s v w _ ready _ _ at_g).
   - exact (ArithmeticTypedProductGrades.predecessor G av bv Zero ranks).
   - eapply (ArithmeticFusedPrepaidBudgetDomain.sorted G O (source s) (tick v) (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
      (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed0 high Dom a X
      (ArithmeticFusedFutureGuardedCompletion.target_model G s v st) mk tx).
     eapply ArithmeticFusedIndexedMemoryResult.project;exact dfamily. }
 pose (budget:=ArithmeticFusedMemoryActivation.funded G O s v w _ ready model old_width paid).
 eapply continue.
 - constructor;[exact budget|exact (C.bound_eq ready)|eapply ArithmeticFusedGradedCaptureBody.initial;exact ready|
     eapply transitive;[exact identity_room|exact (ArithmeticFusedCapturedActivation.width_bound budget)]| |].
   + eapply (ArithmeticFusedIndexedNestedOperands.argument G s v w _ ready (ArithmeticFusedGradedCaptureBody.initial _ _ _ _ _ ready));[exact arg_ty|do 3 eapply and_left;exact ap|exact zero].
   + eapply (ArithmeticFusedIndexedNestedOperands.classifier_price G s v w _ ready (ArithmeticFusedGradedCaptureBody.initial _ _ _ _ _ ready));[exact fn_ty|do 2 eapply and_left;exact function].
 - do 2 eapply and_left;exact ap.
 - do 3 eapply and_left;exact fp.
 - eapply imp_elim;[eapply imp_elim;[exact (and_right _ _ _ fp)|exact (ArithmeticFusedMemoryActivation.nonliteral G s v f arg st normal_app)]|exact head].
Defined.
End ArithmeticFusedIndexedNestedStrict.
Print Assumptions ArithmeticFusedIndexedNestedStrict.from_strict.
