(** Execute the two physical binder cases using only their actual ORIGINAL
    typing premises and family IHs. Bounded witnesses are opened below. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticModelCarrier
 ArithmeticTypingOffsetModels ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureBinderReturn
 ArithmeticFusedFutureTypedBinder ArithmeticFusedFutureTypingDepth ArithmeticFusedFutureSourceReserve ArithmeticFusedFutureSourceNormality
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureFamilyInstance
 ArithmeticFusedFutureFamilyChild ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedResult ArithmeticFusedFutureGuardedOutputs
 ArithmeticFusedFutureGuardedParent ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedEnvironmentWidth
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticFusedFutureBinderExecution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureBinderInputs.ArithmeticFusedFutureBinderInputs.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition point s v t A u V:=ArithmeticFusedFutureGuardedResult.point (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v) t A u V.
Definition result s v t A:=ArithmeticFusedFutureGuardedResult.result (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
 (ArithmeticFusedEnvironmentWidth.limit (bound s)) t A.
Definition output s v lam p:=result s v (subject lam p) (classifier lam p).
Lemma point_ren s v t A u V f:rename_formula f (point s v t A u V)=point (move_setup f s) (move_frame f v)
 (rename_term f t) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. unfold point;rewrite ArithmeticFusedFutureGuardedResult.point_ren,local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren;reflexivity. Qed.
Lemma result_ren s v t A f:rename_formula f (result s v t A)=result (move_setup f s) (move_frame f v) (rename_term f t) (rename_term f A).
Proof. unfold result;rewrite ArithmeticFusedFutureGuardedResult.result_ren,local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,ArithmeticFusedEnvironmentWidth.limit_ren;reflexivity. Qed.
Lemma output_ren s v lam p f:rename_formula f (output s v lam p)=output (move_setup f s) (move_frame f v) lam (pmap f p).
Proof. unfold output;rewrite result_ren,subject_ren,classifier_ren;reflexivity. Qed.
Definition child s v q:=ArithmeticFusedFutureBinderReturn.setup s v q.
Definition after s v A Y H0:=ArithmeticFusedFutureBinderReturn.frame s v A Y H0 (remaining v) (insertion v).
Lemma child_ren s v q f:move_setup f (child s v q)=child (move_setup f s) (move_frame f v) (pmap f q).
Proof.
 pose (z:=move_setup f s).
 change (Setup (origin z) (rename_parameters f (ArithmeticFusedFutureBinderReturn.worker s v q))
  (worker z) (maps z) (tables z) (src_graph z) (src_normal z) (src_worker z) (src_entries z) (src_maps z)
  (original_ctx z) (original_target z) (width z) (bound z) (price z) (duration z)=
  child z (move_frame f v) (pmap f q)).
 rewrite ArithmeticFusedFutureTypedBinder.worker_ren;reflexivity.
Qed.
Lemma after_ren s v A Y H0 f:move_frame f (after s v A Y H0)=
 after (move_setup f s) (move_frame f v) (rename_term f A) (rename_term f Y) (rename_term f H0).
Proof.
 change (Frame (Succ (rename_term f (tick v)))
  (rename_term f (ArithmeticJointWorkerData.next_data (physical s) (clock v) (cost v)))
  (rename_term f (ArithmeticJointWorkerData.logarithm (clock v)))
  (rename_term f (source_depth v)) (rename_term f (target_depth v)) (Succ (rename_term f (passed v)))
  (Succ (rename_term f (arity v))) (rename_term f (binary GExtend (domain v) A))
  (Succ (rename_term f (depth v))) (rename_term f (binary GExtend (ArithmeticFusedFutureFrameEntries.context v) Y))
  (rename_term f (ArithmeticLiftedEnvironmentSyntax.lifted H0)) (rename_term f (remaining v)) (rename_term f (insertion v))
  (rename_term f (ArithmeticJointWorkerData.next_data (physical s) (clock v) (cost v)))=
  after (move_setup f s) (move_frame f v) (rename_term f A) (rename_term f Y) (rename_term f H0)).
 rewrite ArithmeticJointWorkerDataGuards.next_data_rename,ArithmeticJointWorkerData.logarithm_rename,
  !ArithmeticBinaryConstructors.binary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity.
Qed.
Section Binder.
Variables (G:list formula) (s:setup) (v:ArithmeticFusedFutureFrameEntries.frame) (w Z:term)
 (lam:bool) (p:nat->term) (M:context G s v w Z lam p).
Let F:=frame M.
Let old:=facts F Started.
Let mo:=facts F OriginModel.
Definition source_typing t A (ty:derives G (typing (origin s) (arity v) (domain v) t A)):
 derives G (typing (ArithmeticFusedFutureFrameEntries.classifier s) (arity v) (domain v) t A).
Proof. eapply ArithmeticFusedFutureTypingDepth.original_fact;[exact old|].
 exact (ArithmeticFusedFutureSourceNormality.original G s v _ _ mo old ty). Defined.
Definition source_syntax op xs (h:derives G (fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) op xs)):
 derives G (fact (syntax_table (ArithmeticFusedFutureFrameEntries.classifier s))
  (Succ (syntax_bound (ArithmeticFusedFutureFrameEntries.classifier s))) op xs).
Proof.
 eapply ArithmeticModelCarrier.original_fact;[|exact (original_model _ _ mo)| |exact h].
 - eapply transitive;[apply ArithmeticFusedFutureSourceReserve.syntax|].
   exact (ArithmeticTypingOffsetModels.source_target_bound G (independent s) (and_left _ _ _ (and_right _ _ _ old))).
 - exact (original_model _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ old)))).
Defined.
Definition domain_result:derives G (result s v (p 0) (unary TSort (p 3))).
Proof. exact (ArithmeticFusedFutureFamilyInstance.use_concrete G s v w Z _ _ (clock_eq F) (fields F)
 (source M DomainIH) old (facts F Retained) (facts F Profile) (facts F Window) (domain_normal _ _ _ _ _ _ _ M)). Defined.
Variables (Y V H0:term) (q:nat->term)
 (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v q)))
 (joint:derives G (ArithmeticFusedFutureTypedBinder.joint s v (p 0) Y q))
 (shift:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v (p 0) Y q H0)).
Let c:=child s v q.
Let a:=after s v (p 0) Y H0.
Definition resumed:derives G (ArithmeticFusedFutureTypedBinder.resumed_for true s v w (p 0) Y q H0 (remaining v) (insertion v)).
Proof. exact (ArithmeticFusedFutureFamilyChild.resumed G s v w (p 0) Y H0 (p 1) (unary TSort (p 5)) q
 (width_eq F) (bound_eq F) (clock_eq F) mo (facts F Funding) old (facts F Profile) (facts F SourceFloor)
 fresh joint shift (facts F TimeRoom) (source M RangeType)). Defined.
Definition child_result t U
 (tables:forall i,i<4->derives G (Le (q i) (ArithmeticFusedFutureTypedBinder.reserve s)))
 (typed:derives G (typing (origin s) (Succ (arity v)) (child_ctx v p) t U))
 (ih:derives G (ArithmeticFusedFutureFrameFamily.spec (family s v w Z) (Succ (arity v)) (child_ctx v p) t U))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (Succ (arity v)) t)):
 derives G (result c a t U).
Proof.
 eapply (ArithmeticFusedFutureFamilyChild.run G s v w Z (p 0) Y H0 t U q
 (width_eq F) (bound_eq F) (clock_eq F) mo (facts F Funding) old (facts F Profile) (facts F SourceFloor)
 fresh joint shift (facts F TimeRoom) typed (facts F Window));
 [field (facts F Capacities)|field (facts F Capacities)|field (facts F Capacities)|field (facts F Capacities)|
 field (facts F Capacities)|exact tables|exact (fields F 15 ltac:(lia))|exact ih|exact nf].
Defined.
End Binder.
Definition product_at G s v w Z p (M:context G s v w Z false p) Y V H0 q z Vz
 (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v q)))
 (joint:derives G (ArithmeticFusedFutureTypedBinder.joint s v (p 0) Y q))
 (shift:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v (p 0) Y q H0))
 (by0:derives G (Le Y (ArithmeticFusedEnvironmentWidth.limit (bound s))))
 (bz:derives G (Le z (ArithmeticFusedEnvironmentWidth.limit (bound s))))
 (dom:derives G (point s v (p 0) (unary TSort (p 3)) Y V))
 (cod:derives G (point (child s v q) (after s v (p 0) Y H0) (p 1) (unary TSort (p 5)) z Vz)):
 derives G (output s v false p).
Proof.
 pose (F:=frame M).
 pose proof (resumed G s v w Z false p M Y H0 q fresh joint shift) as next.
 eapply (ArithmeticFusedFutureGuardedParent.product G s v w (p 0) Y H0 q (width_eq F) (bound_eq F) (price_eq F)
  (facts F Funding) (facts F Started) (facts F Retained) (facts F SourceFloor) (facts F Profile) (facts F Window)
  fresh shift (and_left _ _ _ next) by0 (p 1) z Vz V (p 3) (p 4) (p 5) (p 6) (p 7) (p 8)).
 - exact (source_typing G s v w Z false p M _ _ (source M ParentType)).
 - exact dom.
 - exact cod.
 - exact (source_syntax G s v w Z false p M _ _ (source M DomainGrade)).
 - exact (source_syntax G s v w Z false p M _ _ (source M RangeGrade)).
 - exact (source_syntax G s v w Z false p M _ _ (source M FormGrade)).
 - exact (source_syntax G s v w Z false p M _ _ (source M FormMaximum)).
 - exact bz.
Defined.
Definition abstraction_at G s v w Z p (M:context G s v w Z true p) Y V H0 q z Vz u Vu
 (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v q)))
 (joint:derives G (ArithmeticFusedFutureTypedBinder.joint s v (p 0) Y q))
 (shift:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v (p 0) Y q H0))
 (by0:derives G (Le Y (ArithmeticFusedEnvironmentWidth.limit (bound s))))
 (bz:derives G (Le z (ArithmeticFusedEnvironmentWidth.limit (bound s))))
 (bu:derives G (Le u (ArithmeticFusedEnvironmentWidth.limit (bound s))))
 (dom:derives G (point s v (p 0) (unary TSort (p 3)) Y V))
 (cod:derives G (point (child s v q) (after s v (p 0) Y H0) (p 1) (unary TSort (p 5)) z Vz))
 (body:derives G (point (child s v q) (after s v (p 0) Y H0) (p 2) (p 1) u Vu)):
 derives G (output s v true p).
Proof.
 pose (F:=frame M).
 pose proof (resumed G s v w Z true p M Y H0 q fresh joint shift) as next.
 eapply (ArithmeticFusedFutureGuardedParent.abstraction G s v w (p 0) Y H0 q (width_eq F) (bound_eq F) (price_eq F)
  (facts F Funding) (facts F Started) (facts F Retained) (facts F SourceFloor) (facts F Profile) (facts F Window)
  fresh shift (and_left _ _ _ next) by0 (p 1) (p 2) z u Vz Vu V (p 3) (p 4) (p 5) (p 6)).
 - exact (source_typing G s v w Z true p M _ _ (source M ParentType)).
 - exact dom.
 - exact cod.
 - exact body.
 - exact (source_syntax G s v w Z true p M _ _ (source M DomainGrade)).
 - exact (source_syntax G s v w Z true p M _ _ (source M RangeGrade)).
 - exact bz.
 - exact bu.
 - field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ next))).
Defined.
Record selected G s v w Z lam p Y V H0 q:=Selected {
 selected_input:context G s v w Z lam p;
 selected_fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v q));
 selected_joint:derives G (ArithmeticFusedFutureTypedBinder.joint s v (p 0) Y q);
 selected_shift:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v (p 0) Y q H0);
 selected_tables:forall i,i<4->derives G (Le (q i) (ArithmeticFusedFutureTypedBinder.reserve s));
 selected_bound:derives G (Le Y (ArithmeticFusedEnvironmentWidth.limit (bound s)));
 selected_domain:derives G (point s v (p 0) (unary TSort (p 3)) Y V) }.
Arguments selected_input {G s v w Z lam p Y V H0 q} _.
Arguments selected_fresh {G s v w Z lam p Y V H0 q} _.
Arguments selected_joint {G s v w Z lam p Y V H0 q} _.
Arguments selected_shift {G s v w Z lam p Y V H0 q} _.
Arguments selected_tables {G s v w Z lam p Y V H0 q} _ _ _.
Arguments selected_bound {G s v w Z lam p Y V H0 q} _.
Arguments selected_domain {G s v w Z lam p Y V H0 q} _.
Definition selected_transport G J f s v w Z lam p Y V H0 q
 (move:forall X,derives G X->derives J (rename_formula f X)) (M:selected G s v w Z lam p Y V H0 q):
 selected J (move_setup f s) (move_frame f v) (rename_term f w) (rename_term f Z) lam (pmap f p)
 (rename_term f Y) (rename_term f V) (rename_term f H0) (pmap f q).
Proof.
 constructor.
 - exact (ArithmeticFusedFutureBinderInputs.transport G J f s v w Z lam p move (selected_input M)).
 - pose proof (move _ (selected_fresh M)) as h;rewrite conditions_rename,ArithmeticFusedFutureTypedBinder.worker_ren in h;exact h.
 - pose proof (move _ (selected_joint M)) as h;rewrite ArithmeticFusedFutureTypedBinder.joint_ren in h;exact h.
 - pose proof (move _ (selected_shift M)) as h;rewrite (ArithmeticFusedFutureTypedBinder.shifted_ren_for true) in h;exact h.
 - intros i hi;pose proof (move _ (selected_tables M i hi)) as h;cbn [rename_formula] in h;rewrite reserve_ren in h;exact h.
 - pose proof (move _ (selected_bound M)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in h;exact h.
 - pose proof (move _ (selected_domain M)) as h;rewrite point_ren,ArithmeticArgumentPruning.unary_rename in h;exact h.
Defined.
Lemma child_point_ren s v p Y H0 q t A u V f:
 rename_formula f (point (child s v q) (after s v (p 0) Y H0) t A u V)=
 point (child (move_setup f s) (move_frame f v) (pmap f q))
 (after (move_setup f s) (move_frame f v) (pmap f p 0) (rename_term f Y) (rename_term f H0))
 (rename_term f t) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. rewrite point_ren,child_ren,after_ren;reflexivity. Qed.
Definition after_range G s v w Z lam p Y V H0 q (M:selected G s v w Z lam p Y V H0 q) z Vz
 (bz:derives G (Le z (ArithmeticFusedEnvironmentWidth.limit (bound s))))
 (cod:derives G (point (child s v q) (after s v (p 0) Y H0) (p 1) (unary TSort (p 5)) z Vz)):
 derives G (output s v lam p).
Proof.
 destruct lam.
 - pose (I:=selected_input M).
   pose proof (child_result G s v w Z true p I Y H0 q (selected_fresh M) (selected_joint M) (selected_shift M)
    (p 2) (p 1) (selected_tables M) (source I BodyType) (source I BodyIH) (body_normal _ _ _ _ _ _ I)) as body.
   eapply ArithmeticFusedFutureGuardedOutputs.open_result;[exact body|].
   intros J f move u Vu bu bvu raw.
   pose (M0:=selected_transport G J f s v w Z true p Y V H0 q move M).
   rewrite output_ren.
   pose proof (move _ bz) as zz;cbn [rename_formula] in zz;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in zz.
   pose proof (move _ cod) as cc;rewrite child_point_ren,ArithmeticArgumentPruning.unary_rename in cc.
   rewrite local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,child_ren,after_ren in raw.
   rewrite ArithmeticFusedEnvironmentWidth.limit_ren in bu.
   exact (abstraction_at J _ _ _ _ _ (selected_input M0) _ _ _ _ _ _ u Vu
    (selected_fresh M0) (selected_joint M0) (selected_shift M0) (selected_bound M0) zz bu (selected_domain M0) cc raw).
 - exact (product_at G s v w Z p (selected_input M) Y V H0 q z Vz
    (selected_fresh M) (selected_joint M) (selected_shift M) (selected_bound M) bz (selected_domain M) cod).
Defined.
Definition at_binder G s v w Z lam p Y V H0 q (M:selected G s v w Z lam p Y V H0 q):
 derives G (output s v lam p).
Proof.
 pose (I:=selected_input M).
 pose proof (child_result G s v w Z lam p I Y H0 q (selected_fresh M) (selected_joint M) (selected_shift M)
  (p 1) (unary TSort (p 5)) (selected_tables M) (source I RangeType) (source I RangeIH) (range_normal _ _ _ _ _ _ _ I)) as cod.
 eapply ArithmeticFusedFutureGuardedOutputs.open_result;[exact cod|].
 intros J f move z Vz bz bvz raw.
 pose (M0:=selected_transport G J f s v w Z lam p Y V H0 q move M).
 rewrite output_ren.
 rewrite local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,child_ren,after_ren,ArithmeticArgumentPruning.unary_rename in raw.
 rewrite ArithmeticFusedEnvironmentWidth.limit_ren in bz.
 exact (after_range J _ _ _ _ lam _ _ _ _ _ M0 z Vz bz raw).
Defined.
Definition after_domain G s v w Z lam p (M:context G s v w Z lam p) Y V
 (by0:derives G (Le Y (ArithmeticFusedEnvironmentWidth.limit (bound s))))
 (dom:derives G (point s v (p 0) (unary TSort (p 3)) Y V)):
 derives G (output s v lam p).
Proof.
 pose (F:=frame M).
 pose proof (ArithmeticFusedFutureFamilyBinder.allocate G s v (p 0) (p 3) (p 4) Y V (p 1) (unary TSort (p 5))
  (clock_eq F) (facts F OriginModel) (facts F Started) (facts F Retained) (facts F TimeRoom) (facts F RootWf)
  (source M DomainType) (domain_normal _ _ _ _ _ _ _ M) (source M DomainGrade) dom (source M RangeType)) as allocation.
 eapply (ArithmeticFusedFutureTypedBinder.open_step_for true);[exact allocation|].
 intros J f move q H0 tables hb fresh joint shift.
 rewrite output_ren.
 eapply at_binder;constructor.
 - exact (ArithmeticFusedFutureBinderInputs.transport G J f s v w Z lam p move M).
 - exact fresh.
 - exact joint.
 - exact shift.
 - intros i hi;pose proof (tables i hi) as b;rewrite reserve_ren in b;exact b.
 - pose proof (move _ by0) as b;cbn [rename_formula] in b;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in b;exact b.
 - pose proof (move _ dom) as d;rewrite point_ren,ArithmeticArgumentPruning.unary_rename in d;exact d.
Defined.
Definition execute G s v w Z lam p (M:context G s v w Z lam p):derives G (output s v lam p).
Proof.
 eapply ArithmeticFusedFutureGuardedOutputs.open_result;[exact (domain_result G s v w Z lam p M)|].
 intros J f move Y V by0 bv raw.
 rewrite output_ren.
 rewrite local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,ArithmeticArgumentPruning.unary_rename in raw.
 rewrite ArithmeticFusedEnvironmentWidth.limit_ren in by0.
 exact (after_domain J _ _ _ _ lam _ (ArithmeticFusedFutureBinderInputs.transport G J f s v w Z lam p move M) Y V by0 raw).
Defined.
End ArithmeticFusedFutureBinderExecution.
Print Assumptions ArithmeticFusedFutureBinderExecution.domain_result.
Print Assumptions ArithmeticFusedFutureBinderExecution.child_result.
Print Assumptions ArithmeticFusedFutureBinderExecution.product_at.
Print Assumptions ArithmeticFusedFutureBinderExecution.abstraction_at.
Print Assumptions ArithmeticFusedFutureBinderExecution.execute.
