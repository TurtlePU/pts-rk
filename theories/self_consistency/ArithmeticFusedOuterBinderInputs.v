(** The weighted earlier rows needed by one original rank-one binder. The
    physical declaration stays at its caller's grade. Both children use
    the successor source index on the fresh-headed frame. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureBinderExecution
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureSourceMemory
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedMemoryFamily ArithmeticFusedGradedFamily ArithmeticFusedIndexedMemoryFamily ArithmeticFusedIndexedMemoryResult
 ArithmeticFusedFramedFunding ArithmeticFusedOuterGrade ArithmeticFusedPrepaidBudgetScale ArithmeticFusedGradedLookup ArithmeticFusedCapturedNumerics
 ArithmeticFusedEnvironmentWidth ArithmeticFusedFutureFrameFamily ArithmeticFusedZeroFrameWitnesses ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseAssignments ArithmeticFusedFutureGuardedWorld.
Module ArithmeticFusedOuterBinderInputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation sort:=(unary TSort). Local Abbreviation rn:=rename_term. Local Abbreviation pm:=ArithmeticFusedFutureBinderInputs.pmap.
Local Abbreviation abs0:=ArithmeticFusedPrepaidBudgetScale.absolute. Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds. Local Abbreviation cx:=ArithmeticFusedFutureBinderInputs.child_ctx.
Local Abbreviation src:=ArithmeticFusedFutureBinderInputs.subject. Local Abbreviation cl:=ArithmeticFusedFutureBinderInputs.classifier.
Local Abbreviation lo:=ArithmeticFusedIndexedMemoryFamily.spec.
Definition family O s v w Z g:=ArithmeticFusedMemoryFamily.Family
 (ArithmeticFusedGradedFamily.Family (ArithmeticFusedFutureBinderInputs.family s v w Z) (seed s) (abs0 O g)) O.
Lemma family_ren O s v w Z g f:ArithmeticFusedMemoryFamily.ren f (family O s v w Z g)=
 family (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (rn f g).
Proof. unfold family,ArithmeticFusedMemoryFamily.ren,ArithmeticFusedMemoryFamily.action,ArithmeticFusedGradedFamily.action;
 change (ArithmeticFusedMemoryFamily.Family (ArithmeticFusedGradedFamily.Family
 (ArithmeticFusedFutureFrameFamily.ren f (ArithmeticFusedFutureBinderInputs.family s v w Z)) (rn f (seed s)) (rn f (abs0 O g))) (rename_parameters f O) = family (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (rn f g)).
 rewrite ArithmeticFusedFutureBinderInputs.family_ren,ArithmeticFusedOuterGrade.seed_ren;reflexivity. Qed.
Definition input O s v w Z g lam p i:=match i with
 |ArithmeticFusedFutureBinderInputs.DomainIH=>lo (family O s v w Z g) (arity v) (domain v) (p 0) (sort (p 3))
 |ArithmeticFusedFutureBinderInputs.RangeIH=>lo (family O s v w Z (Succ g)) (Succ (arity v)) (cx v p) (p 1) (sort (p 5))
 |ArithmeticFusedFutureBinderInputs.BodyIH=>if lam then lo (family O s v w Z (Succ g)) (Succ (arity v)) (cx v p) (p 2) (p 1) else Eq Zero Zero
 |_=>ArithmeticFusedFutureBinderInputs.input s v w Z lam p i end.
Lemma input_ren O s v w Z g lam p i f:rename_formula f (input O s v w Z g lam p i)=input
 (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (rn f g) lam (pm f p) i.
Proof. destruct i;try apply ArithmeticFusedFutureBinderInputs.input_ren;cbn [input];try destruct lam;try reflexivity;
 rewrite ArithmeticFusedIndexedMemoryFamily.spec_ren,family_ren;repeat first [rewrite ArithmeticFusedFutureBinderInputs.child_ctx_ren|rewrite ArithmeticArgumentPruning.unary_rename];reflexivity. Qed.
Record scene G O s v w Z g lam p:=Scene {
 ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z;
 observer:derives G (Le (normal_bound O) (ArithmeticFusedCapturedNumerics.carrier s));
 index:derives G (Le g (ArithmeticFusedCapturedNumerics.carrier s));
 lookup:derives G (ArithmeticFusedGradedLookup.state (target s) (seed s) (abs0 O g) (depth v) (context v));
 retained:derives G (ArithmeticFusedFutureSourceMemory.memory O s v);
 source:forall i,derives G (input O s v w Z g lam p i) }.
Arguments ready {G O s v w Z g lam p} _. Arguments observer {G O s v w Z g lam p} _. Arguments index {G O s v w Z g lam p} _.
Arguments lookup {G O s v w Z g lam p} _. Arguments retained {G O s v w Z g lam p} _. Arguments source {G O s v w Z g lam p} _ _.
Definition carry G J f O s v w Z g lam p (mv:ArithmeticFusedZeroFrameWitnesses.move G J f) (scene0:scene G O s v w Z g lam p):
 scene J (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (rn f g) lam (pm f p).
Proof.
 constructor;[exact (ArithmeticFusedFutureFamilyContext.transport _ _ _ _ _ _ _ mv (ready scene0))| | | | |].
 - pose proof (mv _ (observer scene0)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedCapturedNumerics.carrier_ren in h;exact h.
 - pose proof (mv _ (index scene0)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedCapturedNumerics.carrier_ren in h;exact h.
 - pose proof (mv _ (lookup scene0)) as h;rewrite ArithmeticFusedGradedLookup.state_ren,target_ren,ArithmeticFusedOuterGrade.seed_ren in h;exact h.
 - pose proof (mv _ (retained scene0)) as h;rewrite ArithmeticFusedFutureSourceMemory.memory_ren in h;exact h.
 - intro i;pose proof (mv _ (source scene0 i)) as h;rewrite input_ren in h;exact h.
Defined.
Definition point O s v g t A u V:=ArithmeticFusedIndexedMemoryResult.point O (ArithmeticFusedFutureFrameEntries.source s) (tick v) (local s v) (worlds s v) (seed s) (abs0 O g) t A u V.
Definition result O s v g t A:=ArithmeticFusedIndexedMemoryResult.result O (ArithmeticFusedFutureFrameEntries.source s) (tick v) (local s v) (worlds s v)
 (ArithmeticFusedEnvironmentWidth.limit (bound s)) (seed s) (abs0 O g) t A.
Lemma point_ren O s v g t A u V f:rename_formula f (point O s v g t A u V)=point (rename_parameters f O) (move_setup f s) (move_frame f v)
 (rn f g) (rn f t) (rn f A) (rn f u) (rn f V).
Proof. unfold point;rewrite ArithmeticFusedIndexedMemoryResult.point_ren,local_ren,source_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,ArithmeticFusedOuterGrade.seed_ren;reflexivity. Qed.
Lemma result_ren O s v g t A f:rename_formula f (result O s v g t A)=result (rename_parameters f O) (move_setup f s) (move_frame f v)
 (rn f g) (rn f t) (rn f A).
Proof. unfold result;rewrite ArithmeticFusedIndexedMemoryResult.result_ren,local_ren,source_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,
 ArithmeticFusedOuterGrade.seed_ren,ArithmeticFusedEnvironmentWidth.limit_ren;reflexivity. Qed.
Definition goal O s v g lam p:=result O s v g (src lam p) (cl lam p).
Lemma goal_ren O s v g lam p f:rename_formula f (goal O s v g lam p)=
 goal (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f g) lam (pm f p).
Proof. unfold goal;rewrite result_ren,ArithmeticFusedFutureBinderInputs.subject_ren,ArithmeticFusedFutureBinderInputs.classifier_ren;reflexivity. Qed.
Definition open_result G O s v g t A X (h:derives G (result O s v g t A))
 (next:forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f->forall u V,
 derives J (Le u (ArithmeticFusedEnvironmentWidth.limit (bound (move_setup f s))))->
 derives J (Le V (ArithmeticFusedEnvironmentWidth.limit (bound (move_setup f s))))->
 derives J (point (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f g) (rn f t) (rn f A) u V)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticFusedIndexedMemoryResult.eliminate;[|exact h]. unfold ArithmeticQuantifierBlocks.raise.
 pose (f:=fun i:nat=>2+i). match goal with |- derives (?F0::?K) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 (ArithmeticFusedEnvironmentWidth.limit (bound s)) G F0) end.
 eapply (next _ f mv (Var 1) (Var 0)).
 - cbn [move_setup bound];rewrite <-ArithmeticFusedEnvironmentWidth.limit_ren;apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - cbn [move_setup bound];rewrite <-ArithmeticFusedEnvironmentWidth.limit_ren;apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - unfold point. rewrite <-local_ren,<-source_ren,<-ArithmeticFusedFutureGuardedFrame.worlds_ren,<-ArithmeticFusedOuterGrade.seed_ren.
   apply here.
Defined.
End ArithmeticFusedOuterBinderInputs.
Print Assumptions ArithmeticFusedOuterBinderInputs.carry.
Print Assumptions ArithmeticFusedOuterBinderInputs.open_result.
