(** Residual closure of rank-one product and abstraction on the physical
    frame. Both lifted premises are queried at the same weighted source grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticFusedFramedPrices ArithmeticFusedPathAnnotation ArithmeticAdditionOrder ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticDiscreteOrder ArithmeticAdditionCancellation
 ArithmeticTypingOffsetParameters ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryFunctionality ArithmeticHereditaryFunctionLeaves
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedBinder
 ArithmeticFusedFutureGuardedAssembly ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureGuardedQuotation
 ArithmeticFusedFutureGuardedResult ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureBinderReturn ArithmeticFusedFutureWindow
 ArithmeticFusedFramedFunding ArithmeticFusedOuterBinderPrices ArithmeticFusedCapturedNumerics ArithmeticFusedPrepaidBudgetScale
 ArithmeticFusedPrepaidBudgetBinder ArithmeticFusedTerminalProductGrades ArithmeticFusedResidualResult ArithmeticFusedIndexedSlots
 ArithmeticFusedIndexedProductAssembly ArithmeticFusedIndexedProductOutput ArithmeticFusedFramedLambdaAssembly ArithmeticFusedIndexedMemoryResult
 ArithmeticFusedBinderAssembly ArithmeticFusedGradedLookup ArithmeticFusedEnvironmentWidth ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedOuterBinderValidity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend). Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed. Local Abbreviation abs0:=ArithmeticFusedPrepaidBudgetScale.absolute.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds. Local Abbreviation wide:=ArithmeticFusedOuterBinderPrices.width0.
Local Abbreviation world:=ArithmeticFusedOuterBinderPrices.world. Local Abbreviation size:=ArithmeticFusedOuterBinderPrices.size.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)). Local Abbreviation x0:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation valid:=ArithmeticFusedIndexedSlots.result. Local Abbreviation st:=ArithmeticFusedGradedLookup.state.
Local Abbreviation strong s v:=(ArithmeticFusedFutureGuardedResult.point (local s v) (worlds s v)).
Local Abbreviation rich O s v g:=(ArithmeticFusedIndexedMemoryResult.point O (source s) (tick v) (local s v) (worlds s v) (seed s) g).
Local Abbreviation joined:=ArithmeticFusedFutureComputedEntry.joined. Local Abbreviation norm:=ArithmeticFusedPathAnnotation.normal.
Local Abbreviation grade s a i:=(fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]).
Local Abbreviation limit s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Definition ordinary G O s v g t A u V (r:derives G (rich O s v g t A u V)):derives G (strong s v t A u V).
Proof. eapply ArithmeticFusedResidualResult.project_point;exact (and_left _ _ _ (and_left _ _ _ r)). Defined.
Definition sorted G O s v g t a u V (started:derives G (start s v)) (r:derives G (rich O s v g t (sort a) u V)):
 derives G (valid (worlds s v) (seed s) g (depth v) (context v) u (sort a)).
Proof.
 pose proof (ordinary _ _ _ _ _ _ _ _ _ r) as raw. eapply ArithmeticFusedIndexedProductOutput.transport;[apply eq_reflexivity| |].
 - apply ArithmeticEquality.symmetry;eapply (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker (K s))
   (Succ Zero) (depth v) (env v) a V);[exact (ArithmeticFusedFutureGuardedBinder.functional _ _ _ started)|
   field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ raw))))].
 - exact (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ r)))).
Defined.
Definition aligned G O s v g t A a u V Y Z (started:derives G (start s v))
 (r:derives G (rich O s v g t A u V)) (c:derives G (rich O s v g A a Y Z)):
 derives G (valid (worlds s v) (seed s) g (depth v) (context v) u Y).
Proof.
 pose proof (ordinary _ _ _ _ _ _ _ _ _ r) as raw;pose proof (ordinary _ _ _ _ _ _ _ _ _ c) as cod.
 eapply ArithmeticFusedIndexedProductOutput.transport;[apply eq_reflexivity| |].
 - eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker (K s))
   (Succ Zero) (depth v) (env v) A V Y);[exact (ArithmeticFusedFutureGuardedBinder.functional _ _ _ started)|
   field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ raw))))|
   field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ cod)))].
 - exact (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ r)))).
Defined.
Definition normal_size G s n t (nf:derives G (norm (target s) n t)):derives G (Le t (ArithmeticTypingOffsetParameters.src_bound (target s))).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;t] 1 nf). Defined.
Section Physical.
Context (G:list formula) (O:parameters) (s:setup) (v:frame) (w Z g A b a i l j Y Va B Vb H0:term) (q:nat->term)
 (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z).
Let child:=ArithmeticFusedFutureBinderReturn.setup s v q.
Let after:=ArithmeticFusedFutureBinderReturn.frame s v A Y H0 (remaining v) (insertion v).
Let old:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Started.
Let full:=abs0 O g. Let higher:=abs0 O (Succ g).
Context (bg:derives G (Le g (x0 s))) (bo:derives G (Le (normal_bound O) (x0 s)))
 (next:derives G (start child after)) (en:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (depth after) (env after)))
 (na:derives G (grade s a i)) (nb:derives G (grade s l j))
 (by0:derives G (Le Y (limit s))) (bz:derives G (Le B (limit s)))
 (root:derives G (st (target s) (seed s) full (depth v) (context v)))
 (lifted:derives G (st (target s) (seed s) (Succ full) (depth after) (context after)))
 (dom:derives G (rich O s v full A (sort a) Y Va)) (cod:derives G (rich O child after higher b (sort l) B Vb)).
Let parent:=ordinary _ _ _ _ _ _ _ _ _ dom.
Let range:=ordinary _ _ _ _ _ _ _ _ _ cod.
Let nw:=ArithmeticFusedOuterBinderPrices.span _ _ _ _ _ ready.
Let yr:=ArithmeticFusedOuterBinderPrices.fits _ _ _ _ _ ready _ by0.
Let br:=ArithmeticFusedOuterBinderPrices.fits _ _ _ _ _ ready _ bz.
Let ny:=ArithmeticFusedFutureGuardedQuotation.low_normal G s v A (sort a) Y Va old
 ltac:(field (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Profile)) (and_left _ _ _ parent).
Let nz:=ArithmeticFusedFutureGuardedQuotation.low_normal G child after b (sort l) B Vb next en (and_left _ _ _ range).
Let fixed:=ArithmeticFusedOuterBinderPrices.fixed G s v w Z ready O g Y B a i l j bg bo
 (ArithmeticFusedFutureGuardedLeaves.source_numeral G s v a i old na) (ArithmeticFusedFutureGuardedAssembly.sort_bound G s v A a Y Va old parent)
 (ArithmeticFusedFutureGuardedLeaves.source_numeral G s v l j old nb) (ArithmeticFusedFutureGuardedAssembly.sort_bound G child after b l B Vb next range).
Let lifted_grade:=ArithmeticFusedPrepaidBudgetBinder.next_grade G O g.
Let vdom:=ArithmeticFusedOuterBinderPrices.from_physical G s v w Z ready (seed s) full _ (sorted _ _ _ _ _ _ _ _ _ old dom).
Let vcod:=ArithmeticFusedOuterBinderPrices.from_physical G s v w Z ready (seed s) (Succ full) _
 (ArithmeticFusedTerminalProductGrades.validity _ (worlds s v) (seed s) (Succ full) higher _ lifted_grade (sorted _ _ _ _ _ _ _ _ _ next cod)).
Definition product c cv (nc:derives G (grade s c cv)) (mx:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Maximum [Succ i;j;cv])):
 derives G (valid (worlds s v) (seed s) full (depth v) (context v) (pi Y B) (sort c)).
Proof.
 apply (ArithmeticFusedOuterBinderPrices.to_physical G s v w Z ready).
 eapply (ArithmeticFusedIndexedProductAssembly.product G (world s v) (wide s) (size s) (seed s) full (depth v) (context v) Y B a i l j c cv).
 - unfold ArithmeticFusedIndexedProductAssembly.static;repeat first [solve [field fixed]|
   exact (ArithmeticFusedFramedPrices.world_room G s v w Z (target_depth v) (remaining v) ready)|
   exact (ArithmeticFusedFutureGuardedLeaves.source_numeral _ _ _ _ _ old nc)|exact (ArithmeticFusedFutureGuardedLeaves.source_fact _ _ _ _ _ old mx)|apply and_intro].
 - unfold ArithmeticFusedIndexedProductAssembly.terms;repeat first [exact ny|exact yr|exact (normal_size _ s _ _ ny)|exact (normal_size _ child _ _ nz)|
   exact root|exact lifted|exact vdom|exact vcod|solve [eapply transitive;[apply ArithmeticAdditionOrder.monotone;[apply successor_right,reflexive|apply reflexive]|exact nw]]|apply and_intro].
Defined.
Definition abstraction t u V (bu:derives G (Le u (limit s))) (body:derives G (rich O child after higher t b u V)):
 derives G (valid (worlds s v) (seed s) full (depth v) (context v) (lam Y u) (pi Y B)).
Proof.
 pose proof (ArithmeticFusedFutureGuardedQuotation.low_normal G child after t b u V next en (and_left _ _ _ (ordinary _ _ _ _ _ _ _ _ _ body))) as nu.
 pose proof (ArithmeticFusedOuterBinderPrices.from_physical G s v w Z ready (seed s) (Succ full) _
  (ArithmeticFusedTerminalProductGrades.validity _ (worlds s v) (seed s) (Succ full) higher _ lifted_grade (aligned _ _ _ _ _ _ _ _ _ _ _ _ next body cod))) as vb.
 apply (ArithmeticFusedOuterBinderPrices.to_physical G s v w Z ready).
 eapply (ArithmeticFusedFramedLambdaAssembly.abstraction G (world s v) (wide s) (size s) (seed s) full (depth v) (context v) Y u B a i l j);[exact fixed|].
 unfold ArithmeticFusedFramedLambdaAssembly.terms;repeat first [exact ny|exact nz|exact yr|exact br|exact (normal_size _ s _ _ ny)|
  exact (normal_size _ child _ _ nz)|exact (normal_size _ child _ _ nu)|exact nw|exact root|exact lifted|exact vdom|exact vcod|exact vb|apply and_intro].
Defined.
End Physical.
End ArithmeticFusedOuterBinderValidity.
Print Assumptions ArithmeticFusedOuterBinderValidity.product.
Print Assumptions ArithmeticFusedOuterBinderValidity.abstraction.
