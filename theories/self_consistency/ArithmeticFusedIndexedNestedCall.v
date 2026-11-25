(** A computed inner application supplies its augmented captured origin directly from its strict outer row. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedIndexedMemoryWindow ArithmeticFusedIndexedMemoryNamed ArithmeticFusedIndexedMemoryResult ArithmeticFusedIndexedMemoryFamily ArithmeticFusedPrepaidBudgetRule ArithmeticFusedCapturedSlotOriginCall ArithmeticFusedGradedCaptureBody ArithmeticFusedZeroSelection ArithmeticOffsetIdentityBudget ArithmeticFusedMemoryCall ArithmeticFusedCapturedActivation.
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedIndexedNestedStrict ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedFutureComputedEntry ArithmeticFusedCapturedPrefix ArithmeticFusedResidualResult ArithmeticFusedIndexedNestedOperands StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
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
Module ArithmeticFusedIndexedNestedCall.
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
Section Paid.
Context (G:list formula) (O:parameters) (s:setup) (v:frame) (w Z seed0 g j tab L e f arg Dom Cod a av b bv:term).
Let step0:=ArithmeticFusedMemoryHorizon.step O.
Let h:=Add (W.stride O) e.
Let high:=W.absolute O (Succ g).
Let data:=ArithmeticFusedMemorySource.Retained seed0 O.
Context (ready:C.ready G s v w Z)
 (prev:derives G (ArithmeticFusedIndexedMemoryFamily.rows false (ArithmeticFusedApplicationRange.family s v w Z) data step0 (remaining v) j))
 (rows:derives G (R.state (origin s) j tab L)) (bt:derives G (Le tab (R.pool_limit (origin s)))) (bl:derives G (Le L (R.pool_limit (origin s))))
 (fr:derives G (row (origin s) L (arity v) (domain v) f (pi Dom Cod)))
 (ar:derives G (row (origin s) L (arity v) (domain v) arg Dom))
 (dr:derives G (row (origin s) L (arity v) (domain v) Dom (sort a)))
 (cr:derives G (row (origin s) L (Succ (arity v)) (ext (domain v) Dom) Cod (sort b)))
 (ga:derives G (grd (origin s) a av)) (gb:derives G (grd (origin s) b bv))
 (reach:derives G (Le (ArithmeticFusedSourceRange.reserve e step0 (Succ j)) (remaining v)))
 (grade:derives G (Le (Add g (Succ j)) (R.carrier (origin s))))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) seed0 (W.absolute O g) (depth v) (context v)))
 (memory:derives G (ArithmeticFusedFutureSourceMemory.memory O s v)) (normal_app:derives G (nf s (arity v) (app f arg))).
Definition prepare I0 fn X Y u (index:derives G (Le I0 (ArithmeticFusedApplicationRange.capacity s)))
 (win:derives G (ArithmeticFusedFutureWindow.point s v h I0))
 (sf:derives G (rr s v f fn)) (tf:derives G (rr s v (pi Dom Cod) (pi X Y)))
 (sa:derives G (rr s v arg u)) (tx:derives G (rr s v Dom X)) (head:derives G (lambda fn))
 (model:derives G (conditions O))
 (old_width:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (identity_room:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (goal:formula) (nv:=ArithmeticFusedFutureWindow.narrow v h I0)
 (continue:C.ready G s nv w (ArithmeticFusedApplicationRange.box s Z)->
  ArithmeticFusedMemoryCall.inputs G O s nv X Y u->
  derives G (ArithmeticFusedResidualResult.point (local s nv) (ArithmeticFusedFutureGuardedFrame.worlds s nv) seed0 high arg Dom u X)->
  derives G (ArithmeticFusedFutureComputedEntry.joined (local s nv) f (pi Dom Cod) fn (pi X Y))->
  derives G (ArithmeticFusedCapturedSlotOriginReturn.origin O (ArithmeticWorkerConstructionSetup.source (worker s)) (interpretation s)
   (source s) (ArithmeticFusedCapturedPrefix.target s nv) (ArithmeticFusedFutureGuardedFrame.worlds s nv) (bound s) (tick nv) seed0 high
   (depth nv) (context nv) fn (pi X Y))->derives G goal):derives G goal.
Proof.
 pose (st:=C.facts ready C.Started). pose (mo:=C.facts ready C.OriginModel).
 pose (paid:=transitive _ _ _ _ (ArithmeticFusedSourceRange.debit G e step0 j (W.stride O) (reflexive _ _)) reach).
 pose (within:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G h _) paid).
 pose (next:=ArithmeticFusedPathBudget.descend G g j _ grade).
 pose (nr:=ArithmeticFusedPrepaidBudgetWindow.ready G s v w Z h I0 ready within index win).
 pose (old:=ArithmeticFusedPrepaidBudgetRule.original_row G s v w Z _ _ _ _ _ _ _ ready rows fr).
 pose (npi:=ArithmeticFusedFutureSourceNormality.classifier G s v _ _ _ _ mo st old).
 pose (nd:=and_left _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v false (arity v) Dom Cod st npi)).
 pose (children:=P.operands_normal G s v f arg st normal_app).
 pose (get:=ArithmeticFusedIndexedMemoryWindow.strict_at G O s v w Z seed0 g j tab L e I0).
 pose (sfamily:=get f (pi Dom Cod) ready prev rows bt bl fr reach grade root memory (and_left _ _ _ children) index win).
 pose (afamily:=get arg Dom ready prev rows bt bl ar reach grade root memory (and_right _ _ _ children) index win).
 pose (dfamily:=get Dom (sort a) ready prev rows bt bl dr reach grade root memory nd index win).
 eapply (ArithmeticFusedIndexedNestedStrict.from_strict G O s nv w (ArithmeticFusedApplicationRange.box s Z) seed0 high f arg Dom Cod a av b bv fn X Y u).
 - exact nr.
 - exact model.
 - exact old_width.
 - exact identity_room.
 - apply ArithmeticAdditionCancellation.extend_right.
 - exact old.
 - exact (ArithmeticFusedPrepaidBudgetRule.original_row G s v w Z _ _ _ _ _ _ _ ready rows ar).
 - exact (ArithmeticFusedPrepaidBudgetRule.original_row G s v w Z _ _ _ _ _ _ _ ready rows dr).
 - exact (ArithmeticFusedPrepaidBudgetRule.original_row G s v w Z _ _ _ _ _ _ _ ready rows cr).
 - exact ga.
 - exact gb.
 - exact normal_app.
 - exact head.
 - exact sf.
 - exact tf.
 - exact sa.
 - exact tx.
 - exact sfamily.
 - exact afamily.
 - exact dfamily.
 - exact (continue nr).
Defined.
Definition computed_at I0 fn X Y u r (index:derives G (Le I0 (ArithmeticFusedApplicationRange.capacity s)))
 (win:derives G (ArithmeticFusedFutureWindow.point s v h I0))
 (sf:derives G (rr s v f fn)) (tf:derives G (rr s v (pi Dom Cod) (pi X Y)))
 (sa:derives G (rr s v arg u)) (tx:derives G (rr s v Dom X)) (head:derives G (lambda fn))
 (model:derives G (conditions O))
 (old_width:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (identity_room:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (product:derives G (classified (interpretation s) r (depth v) (context v) (pi X Y))):
 derives G (ArithmeticFusedCapturedSlotOriginCall.result O s (ArithmeticFusedFutureWindow.narrow v h I0) seed0 high r).
Proof.
 eapply (prepare I0 fn X Y u index win sf tf sa tx head model old_width identity_room).
 intros selected call operand joined origin0.
 eapply ArithmeticFusedCapturedSlotOriginCall.run;[exact call|exact operand|exact product|exact origin0].
Defined.
End Paid.
Definition computed G O s v w Z:=computed_at G O s v w Z (seed s).
Definition nested G O s v w Z g j tab L e h0 x:=computed G O s v w Z g j tab L e (app h0 x).
End ArithmeticFusedIndexedNestedCall.
Print Assumptions ArithmeticFusedIndexedNestedCall.nested.
