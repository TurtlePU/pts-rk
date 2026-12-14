(** A paid rank-one contraction obtains the domain's sorted result at the
    very table already selected for its operands.  All four typing rows
    and both numerals are original application-rule premises. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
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
Module ArithmeticFusedPrepaidBudgetRule.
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
Definition original_row G s v w Z j T L k D t A (ready:C.ready G s v w Z)
 (rows:derives G (R.state (origin s) j T L)) (r:derives G (row (origin s) L k D t A)):
 derives G (typing (origin s) k D t A).
Proof.
 apply and_intro;[exact (and_left _ _ _ r)|].
 eapply ArithmeticPositiveMonotonicity.use_included;[exact (R.original_rows G _ _ _ _ (C.facts ready C.OriginModel) rows)|
  exact (and_left _ _ _ r)|exact (and_right _ _ _ r)].
Defined.
Definition typed G s v w Z k D t A (ready:C.ready G s v w Z) (orig:derives G (typing (origin s) k D t A)):
 derives G (typing (classifier s) k D t A).
Proof. pose (st:=C.facts ready C.Started). exact (ArithmeticFusedFutureTypingDepth.original_fact G s v _ _ st
 (ArithmeticFusedFutureSourceNormality.original G s v _ _ (C.facts ready C.OriginModel) st orig)). Defined.
Definition number G s v w Z a i (ready:C.ready G s v w Z) (num:derives G (grd (origin s) a i)):
 derives G (grd (classifier s) a i).
Proof. pose (st:=C.facts ready C.Started). pose (m:=and_left _ _ _ (and_right _ _ _ st)).
 eapply ArithmeticModelCarrier.original_fact;[apply (ArithmeticTypingOffsetModels.source_target_bound G (independent s) m)|
  exact (ArithmeticTypingOffsetSetup.source_original G (independent s) m)|exact (ArithmeticTypingOffsetModels.target_original G (independent s) m)|
  exact (ArithmeticFusedFutureSourceNormality.numeral G s v a i (C.facts ready C.OriginModel) st num)].
Defined.
Section Paid.
Context (G:list formula) (O:parameters) (s:setup) (v:frame) (w Z g j tab L e f arg Dom Cod a av b bv:term).
Let step0:=ArithmeticFusedMemoryHorizon.step O.
Let h:=Add (W.stride O) e.
Let high:=W.absolute O (Succ g).
Let data:=ArithmeticFusedMemorySource.Retained (seed s) O.
Context (ready:C.ready G s v w Z)
 (prev:derives G (W.rows false (ArithmeticFusedApplicationRange.family s v w Z) data step0 (remaining v) j))
 (rows:derives G (R.state (origin s) j tab L)) (bt:derives G (Le tab (R.pool_limit (origin s)))) (bl:derives G (Le L (R.pool_limit (origin s))))
 (fr:derives G (row (origin s) L (arity v) (domain v) f (pi Dom Cod)))
 (ar:derives G (row (origin s) L (arity v) (domain v) arg Dom))
 (dr:derives G (row (origin s) L (arity v) (domain v) Dom (sort a)))
 (cr:derives G (row (origin s) L (Succ (arity v)) (ext (domain v) Dom) Cod (sort b)))
 (ga:derives G (grd (origin s) a av)) (gb:derives G (grd (origin s) b bv))
 (reach:derives G (Le (ArithmeticFusedSourceRange.reserve e step0 (Succ j)) (remaining v)))
 (grade:derives G (Le (Add g (Succ j)) (R.carrier (origin s))))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) (seed s) (W.absolute O g) (depth v) (context v)))
 (memory:derives G (ArithmeticFusedFutureSourceMemory.memory O s v)) (normal_app:derives G (nf s (arity v) (app f arg))).
Definition guards I0 fn X Y u (index:derives G (Le I0 (ArithmeticFusedApplicationRange.capacity s)))
 (pair:derives G (P.selected O s v h (seed s) high f (pi Dom Cod) arg Dom I0))
 (sf:derives G (rr s v f fn)) (tf:derives G (rr s v (pi Dom Cod) (pi X Y)))
 (sa:derives G (rr s v arg u)) (tx:derives G (rr s v Dom X)) (head:derives G (lambda fn)):
 derives G (I.inputs O s v h high f (pi Dom Cod) arg Dom I0 fn X Y u).
Proof.
 pose (st:=C.facts ready C.Started). pose (mo:=C.facts ready C.OriginModel).
 pose (paid:=transitive _ _ _ _ (ArithmeticFusedSourceRange.debit G e step0 j (W.stride O) (reflexive _ _)) reach).
 pose (within:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G h _) paid).
 pose (next:=ArithmeticFusedPathBudget.descend G g j _ grade).
 pose (nv:=ArithmeticFusedFutureWindow.narrow v h I0).
 pose (win:=and_left _ _ _ pair). pose (nr:=ArithmeticFusedPrepaidBudgetWindow.ready G s v w Z h I0 ready within index win).
 pose (old:=original_row G s v w Z _ _ _ _ _ _ _ ready rows fr).
 pose (fn_ty:=typed G s v w Z _ _ _ _ ready old).
 pose (arg_ty:=typed G s v w Z _ _ _ _ ready (original_row G s v w Z _ _ _ _ _ _ _ ready rows ar)).
 pose (npi:=ArithmeticFusedFutureSourceNormality.classifier G s v _ _ _ _ mo st old).
 pose (nd:=and_left _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v false (arity v) Dom Cod st npi)).
 pose (at_g:=number G s v w Z a av ready ga). pose (bt_g:=number G s v w Z b bv ready gb).
 pose (mk:=ArithmeticFusedCapturedNumerics.worker_conditions G s v st).
 pose (function:=ArithmeticFusedPrepaidBudgetNamed.named G O (source s) (tick nv) (local s nv)
  (ArithmeticFusedFutureGuardedFrame.worlds s nv) (ArithmeticFusedEnvironmentWidth.limit (bound s)) (seed s) high f (pi Dom Cod) fn (pi X Y)
  mk sf tf (and_left _ _ _ (and_right _ _ _ pair))).
 pose (ranks:=ArithmeticFusedMemoryActivation.source_ranks G O s nv w _ nr (seed s) high f Dom Cod fn (pi X Y) arg a av b bv
  function normal_app head (ArithmeticFusedFutureTypingDepth.original_fact G s v _ _ st nd)
  (typed G s v w Z _ _ _ _ ready (original_row G s v w Z _ _ _ _ _ _ _ ready rows dr))
  (typed G s v w Z _ _ _ _ ready (original_row G s v w Z _ _ _ _ _ _ _ ready rows cr)) at_g bt_g).
 assert (elevated:derives G (ArithmeticFusedGradedLookup.state (target s) (seed s) high (depth v) (context v))).
 { eapply ArithmeticFusedPrepaidBudget.promote_to;[|exact root].
   eapply right_equality;[apply ArithmeticEquality.symmetry,W.strict|apply ArithmeticAdditionCancellation.extend_right]. }
 pose (domain0:=W.child G (ArithmeticFusedApplicationRange.family s v w Z) data step0 (remaining v) j tab L h (Succ g)
    (arity v) (domain v) Dom (sort a) prev rows bt bl dr paid next).
 pose (computed:=P.at_window G O s v w Z h (seed s) high Dom (sort a) I0 ready win index domain0 elevated memory nd).
 eapply I.selected;[exact ready|exact within|exact index|exact pair|exact fn_ty|exact arg_ty|exact sf|exact tf|exact sa|exact tx|].
 eapply (ArithmeticTypedEnvironment.class_intro G (interpretation s) Zero (depth v) (context v) X a av).
 - exact (ArithmeticFusedMemoryActivation.source_fact G s nv w _ nr _ _ at_g).
 - exact (ArithmeticTypedProductGrades.predecessor G av bv Zero ranks).
 - exact (ArithmeticFusedPrepaidBudgetDomain.sorted G O (source s) (tick nv) (local s nv) (ArithmeticFusedFutureGuardedFrame.worlds s nv)
   (ArithmeticFusedEnvironmentWidth.limit (bound s)) (seed s) high Dom a X
   (ArithmeticFusedFutureGuardedCompletion.target_model G s v st) mk tx computed).
Defined.
End Paid.
End ArithmeticFusedPrepaidBudgetRule.
Print Assumptions ArithmeticFusedPrepaidBudgetRule.guards.
