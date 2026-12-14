(** Select the exact entered binder and query each earlier source row on it. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilyChild
 ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureBinderExecution
 ArithmeticFusedFutureBinderReturn ArithmeticFusedFutureTypedBinder ArithmeticFusedFutureTypingDepth ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureSourceMemory
 ArithmeticFusedFuturePhysicalBinder ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureGuardedResult ArithmeticFusedFuturePhysicalShift ArithmeticSupportedEnvironmentComparison
 ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudgetBinder ArithmeticFusedPrepaidBudget ArithmeticFusedGradedLookup ArithmeticFusedFramedFunding
 ArithmeticFusedIndexedMemoryFamily ArithmeticFusedMemoryFamily ArithmeticFusedFutureFrameFamily ArithmeticFusedOuterBinderInputs
 ArithmeticFusedOuterBinderFrame ArithmeticFusedOuterBinderValidity ArithmeticFusedZeroFrameWitnesses ArithmeticFusedEnvironmentWidth
 ArithmeticWorkerConstructionSetup ArithmeticSupportedLiftResult.
Module ArithmeticFusedOuterBinderStage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation scene:=ArithmeticFusedOuterBinderInputs.scene. Local Abbreviation pt:=ArithmeticFusedOuterBinderInputs.point.
Local Abbreviation result:=ArithmeticFusedOuterBinderInputs.result. Local Abbreviation src:=ArithmeticFusedOuterBinderInputs.source.
Local Abbreviation ready:=ArithmeticFusedOuterBinderInputs.ready. Local Abbreviation yb s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Abbreviation sort:=(unary TSort). Local Abbreviation rn:=rename_term. Local Abbreviation pm:=ArithmeticFusedFutureBinderInputs.pmap.
Local Abbreviation cn:=ArithmeticFusedFutureFamilyBinder.normal. Local Abbreviation cx:=ArithmeticFusedFutureBinderInputs.child_ctx.
Local Abbreviation dst:=ArithmeticFusedFutureBinderExecution.after. Local Abbreviation child:=ArithmeticFusedFutureBinderExecution.child.
Local Abbreviation abs0:=ArithmeticFusedPrepaidBudgetScale.absolute. Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed.
Local Abbreviation rdy:=ArithmeticFusedFutureFamilyContext.facts. Local Abbreviation adult:=ArithmeticFusedOuterBinderValidity.ordinary.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let j:=constr:(and_right _ _ _ h) in field j].
Import ArithmeticFusedFutureBinderInputs.ArithmeticFusedFutureBinderInputs.
Record chosen G O s v w Z g lam p Y V q H0:=Chosen{
 input0:scene G O s v w Z g lam p;
 fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v q));
 joint:derives G (ArithmeticFusedFutureTypedBinder.joint s v (p 0) Y q);
 shift:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v (p 0) Y q H0);
 tables:forall i,i<4->derives G (Le (q i) (ArithmeticFusedFutureTypedBinder.reserve s));
 small:derives G (Le Y (yb s)); dom:derives G (pt O s v g (p 0) (sort (p 3)) Y V) }.
Arguments input0 {G O s v w Z g lam p Y V q H0} _. Arguments fresh {G O s v w Z g lam p Y V q H0} _.
Arguments joint {G O s v w Z g lam p Y V q H0} _. Arguments shift {G O s v w Z g lam p Y V q H0} _.
Arguments tables {G O s v w Z g lam p Y V q H0} _ _ _. Arguments small {G O s v w Z g lam p Y V q H0} _.
Arguments dom {G O s v w Z g lam p Y V q H0} _.
Definition carry G J f O s v w Z g lam p Y V q H0 (mv:ArithmeticFusedZeroFrameWitnesses.move G J f)
 (c:chosen G O s v w Z g lam p Y V q H0):
 chosen J (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (rn f g) lam (pm f p) (rn f Y) (rn f V) (pm f q) (rn f H0).
Proof.
 constructor;[exact (ArithmeticFusedOuterBinderInputs.carry _ _ _ _ _ _ _ _ _ _ _ mv (input0 c))| | | | | |].
 - pose proof (mv _ (fresh c)) as h;rewrite conditions_rename,ArithmeticFusedFutureTypedBinder.worker_ren in h;exact h.
 - pose proof (mv _ (joint c)) as h;rewrite ArithmeticFusedFutureTypedBinder.joint_ren in h;exact h.
 - pose proof (mv _ (shift c)) as h;rewrite ArithmeticFusedFutureTypedBinder.shifted_ren_for in h;exact h.
 - intros i hi;pose proof (mv _ (tables c i hi)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedFutureFamilyContext.reserve_ren in h;exact h.
 - pose proof (mv _ (small c)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in h;exact h.
 - pose proof (mv _ (dom c)) as h;rewrite ArithmeticFusedOuterBinderInputs.point_ren,ArithmeticArgumentPruning.unary_rename in h;exact h.
Defined.
Section Source.
Context (G:list formula) (O:parameters) (s:setup) (v:ArithmeticFusedFutureFrameEntries.frame) (w Z g:term) (lam:bool) (p:nat->term) (c:scene G O s v w Z g lam p).
Let r:=ready c. Let old:=rdy r ArithmeticFusedFutureFamilyContext.Started. Let model:=rdy r ArithmeticFusedFutureFamilyContext.OriginModel.
Definition source_typing t A (ty:derives G (typing (origin s) (arity v) (domain v) t A)):
 derives G (typing (ArithmeticFusedFutureFrameEntries.classifier s) (arity v) (domain v) t A).
Proof. eapply ArithmeticFusedFutureTypingDepth.original_fact;[exact old|].
 exact (ArithmeticFusedFutureSourceNormality.original G s v _ _ model old ty). Defined.
Definition domain_nf:derives G (cn s (arity v) (p 0)).
Proof. exact (and_left _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v lam _ _ _ old (src c ParentNormal))). Defined.
Definition range_nf:derives G (cn s (Succ (arity v)) (p 1)).
Proof. destruct lam.
 - exact (and_right _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v false _ _ _ old
   (ArithmeticFusedFutureSourceNormality.classifier G s v _ _ _ _ model old (src c ParentType)))).
 - exact (and_right _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v false _ _ _ old (src c ParentNormal))).
Defined.
Definition domain_result:derives G (result O s v g (p 0) (sort (p 3))).
Proof.
 eapply (ArithmeticFusedIndexedMemoryFamily.use G (ArithmeticFusedOuterBinderInputs.family O s v w Z g)
  (ArithmeticFusedFutureFamilyInstance.coordinates (physical s) v) (arity v) (domain v)).
 - exact (ArithmeticFusedFutureFamilyContext.fields r).
 - exact (src c DomainIH).
 - apply and_intro;[apply and_intro|].
   + exact (ArithmeticFusedFutureFamilyInstance.collect_concrete G s v w Z (ArithmeticFusedFutureFamilyContext.clock_eq r) old
     (rdy r ArithmeticFusedFutureFamilyContext.Retained) (rdy r ArithmeticFusedFutureFamilyContext.Profile) (rdy r ArithmeticFusedFutureFamilyContext.Window)).
   + exact (ArithmeticFusedOuterBinderInputs.lookup c).
   + unfold ArithmeticFusedOuterBinderInputs.family,ArithmeticFusedFutureBinderInputs.family;rewrite ArithmeticFusedMemoryFamily.memory_at,
      ArithmeticFusedFutureFamilyInstance.coordinates_setup,ArithmeticFusedFutureFamilyInstance.coordinates_frame by exact (ArithmeticFusedFutureFamilyContext.clock_eq r).
     exact (ArithmeticFusedOuterBinderInputs.retained c).
 - exact domain_nf.
Defined.
Definition allocation Y V (d:derives G (pt O s v g (p 0) (sort (p 3)) Y V)):
 derives G (ArithmeticFusedFuturePhysicalBinder.step_for true s v (p 0) Y).
Proof.
 eapply (ArithmeticFusedFutureFamilyBinder.allocate G s v (p 0) (p 3) (p 4) Y V (p 1) (sort (p 5)));
 [exact (ArithmeticFusedFutureFamilyContext.clock_eq r)|exact model|exact old|exact (rdy r ArithmeticFusedFutureFamilyContext.Retained)|
 exact (rdy r ArithmeticFusedFutureFamilyContext.TimeRoom)|exact (rdy r ArithmeticFusedFutureFamilyContext.RootWf)|exact (src c DomainType)|
 exact domain_nf|exact (src c DomainGrade)|exact (adult _ _ _ _ _ _ _ _ _ d)|exact (src c RangeType)].
Defined.
End Source.
Section Chosen.
Context (G:list formula) (O:parameters) (s:setup) (v:ArithmeticFusedFutureFrameEntries.frame) (w Z g:term) (lam:bool) (p:nat->term) (Y V:term) (q:nat->term) (H0:term)
 (m:chosen G O s v w Z g lam p Y V q H0).
Let c:=input0 m. Let r:=ready c. Let old:=rdy r ArithmeticFusedFutureFamilyContext.Started. Let model:=rdy r ArithmeticFusedFutureFamilyContext.OriginModel.
Let next:=dst s v (p 0) Y H0. Let c0:=child s v q.
Definition resumed:derives G (ArithmeticFusedFutureTypedBinder.resumed_for true s v w (p 0) Y q H0 (remaining v) (insertion v)).
Proof. exact (ArithmeticFusedFutureFamilyChild.resumed G s v w (p 0) Y H0 (p 1) (sort (p 5)) q
  (ArithmeticFusedFutureFamilyContext.width_eq r) (ArithmeticFusedFutureFamilyContext.bound_eq r) (ArithmeticFusedFutureFamilyContext.clock_eq r)
  model (rdy r ArithmeticFusedFutureFamilyContext.Funding) old (rdy r ArithmeticFusedFutureFamilyContext.Profile)
  (rdy r ArithmeticFusedFutureFamilyContext.SourceFloor) (fresh m) (joint m) (shift m) (rdy r ArithmeticFusedFutureFamilyContext.TimeRoom) (src c RangeType)). Defined.
Definition child_grade:derives G (ArithmeticFusedGradedLookup.state (target s) (seed s) (Succ (abs0 O g)) (depth next) (ArithmeticFusedFutureFrameEntries.context next)).
Proof. eapply ArithmeticFusedOuterBinderFrame.extend with (s:=s) (v:=v) (A:=p 0) (r:=p 3) (V:=V);
 [exact r|exact (ArithmeticFusedOuterBinderInputs.lookup c)|exact (ArithmeticFusedOuterBinderInputs.index c)|exact (ArithmeticFusedOuterBinderInputs.observer c)|
 exact (source_typing _ _ _ _ _ _ _ _ _ c _ _ (src c DomainType))|exact (and_left _ _ _ (adult _ _ _ _ _ _ _ _ _ (dom m)))]. Defined.
Definition query t U (ty:derives G (typing (origin s) (Succ (arity v)) (cx v p) t U))
 (ih:derives G (ArithmeticFusedIndexedMemoryFamily.spec (ArithmeticFusedOuterBinderInputs.family O s v w Z (Succ g)) (Succ (arity v)) (cx v p) t U))
 (nf:derives G (cn s (Succ (arity v)) t)):
 derives G (result O c0 next (Succ g) t U).
Proof.
 eapply ArithmeticFusedOuterBinderFrame.query with (s:=s) (v:=v) (r:=p 3) (V:=V) (w:=w) (Z:=Z);[exact r|
 exact (fresh m)|exact (joint m)|exact (shift m)|exact ty|exact (and_left _ _ _ (adult _ _ _ _ _ _ _ _ _ (dom m)))|
 exact (ArithmeticFusedOuterBinderInputs.retained c)|exact (tables m)| |exact ih|exact nf].
 exact (ArithmeticFusedPrepaidBudget.promote_to _ _ _ _ _ _ _ (ArithmeticFusedPrepaidBudgetBinder.next_grade G O g) child_grade).
Defined.
Definition target_shift:derives G (ArithmeticSupportedLiftResult.shifted (interpretation s) (env v) H0).
Proof.
 eapply (ArithmeticFusedFuturePhysicalShift.target G s v w (p 0) Y H0 (remaining v) (insertion v) q);
 [exact old|rewrite <- (ArithmeticFusedFutureFamilyContext.width_eq r);exact (rdy r ArithmeticFusedFutureFamilyContext.Funding)|
 exact (rdy r ArithmeticFusedFutureFamilyContext.Profile)|exact (rdy r ArithmeticFusedFutureFamilyContext.SourceFloor)|exact (fresh m)|].
 apply and_intro;[exact (and_left _ _ _ (shift m))|].
 eapply (ArithmeticSupportedEnvironmentComparison.environment true);exact (and_right _ _ _ (shift m)).
Defined.
End Chosen.
End ArithmeticFusedOuterBinderStage.
Print Assumptions ArithmeticFusedOuterBinderStage.query.
Print Assumptions ArithmeticFusedOuterBinderStage.allocation.
