(** The original typing leaves establish the actual bounded family result.
    Source facts are promoted through the fixed reserve; no recursive
    typing hypothesis is used at a sort or variable leaf. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingLeafSteps
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount
 ArithmeticFusedZeroSelection ArithmeticScopeCarrier ArithmeticNormalCallBounds
 ArithmeticFusedEnvironmentWidth ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFuturePhysicalChild ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedResult
 ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureTypingDepth ArithmeticFusedFutureFrameFamily
 ArithmeticFusedFutureFamilyActions ArithmeticFusedFutureFamilyInstance.
Module ArithmeticFusedFutureFamilyLeaves.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation rn:=rename_term.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Lemma floor_ren S f:rn f (ArithmeticFusedFuturePhysicalChild.source_floor S)=
 ArithmeticFusedFuturePhysicalChild.source_floor (rename_parameters f S).
Proof.
 unfold ArithmeticFusedFuturePhysicalChild.source_floor;
 cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term].
 rewrite !ArithmeticScopeCarrier.scope_limit_rename,ArithmeticNormalCallBounds.both_rename;reflexivity.
Qed.
Definition concrete G s w v kind code A
 (hw:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s))
 (hm:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (ready:derives G (start s v)) (kept:derives G (stored_for true s v))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (classifier s)) w))
 (prof:derives G (ArithmeticFusedFutureLiftedBudget.state (ArithmeticWorkerConstructionSetup.source (worker s))
  (physical s) w (passed v) (depth v) (arity v) (env v)))
 (window:derives G (ArithmeticTypingOffsetSetup.conditions
  (ArithmeticTypingOffsetReamount.at_amount (target s) (remaining v) (insertion v))))
 (paid:derives G (Le (ArithmeticFusedEnvironmentWidth.limit (bound s)) (price s)))
 (ty:derives G (typing (classifier s) (arity v) (domain v) (unary (ArithmeticTypingLeafSteps.tag kind) code) A))
 (nf:derives G (ArithmeticHereditaryNormalSyntax.normal (classifier s) (arity v) (unary (ArithmeticTypingLeafSteps.tag kind) code))):
 derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
  (ArithmeticFusedEnvironmentWidth.limit (bound s)) (unary (ArithmeticTypingLeafSteps.tag kind) code) A).
Proof.
 destruct s as [O N W maps a R0 Nc Rw Iw q C0 D0 width m credit h].
 cbn [ArithmeticFusedFutureFrameEntries.width bound duration] in hw,hm;subst width m.
 exact (ArithmeticFusedFuturePhysicalChild.guarded_leaf G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit
  fund ready kept small prof window kind code A paid ty nf).
Defined.
Definition leaf_at G s k0 n0 w e Z a k C kind code A
 (hw:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s))
 (hm:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s)))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (common:derives G (ArithmeticFusedFutureFamilyInstance.common s k0 n0))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (classifier s)) w))
 (paid:derives G (Le (ArithmeticFusedEnvironmentWidth.limit (bound s)) (price s)))
 (ty:derives G (typing (origin s) k C (unary (ArithmeticTypingLeafSteps.tag kind) code) A))
 (state:derives G (ArithmeticFusedFutureFrameFamily.state (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z) a k C))
 (nf:derives G (ArithmeticFusedFutureFrameFamily.normal (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z)
  k (unary (ArithmeticTypingLeafSteps.tag kind) code))):
 derives G (ArithmeticFusedFutureFrameFamily.result (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z)
  a k C (unary (ArithmeticTypingLeafSteps.tag kind) code) A).
Proof.
 pose proof (ArithmeticFusedFutureFamilyInstance.restore _ _ _ _ _ _ _ _ _ _ common state) as ready.
 pose (s1:=ArithmeticFusedFutureFamilyInstance.at_setup s a).
 pose (v1:=ArithmeticFusedFutureFamilyInstance.at_frame k0 n0 e a k C).
 pose proof (ArithmeticFusedFutureSourceNormality.original G s1 v1 _ _ mo ready ty) as reserved.
 pose proof (ArithmeticFusedFutureTypingDepth.original_fact _ _ _ _ _ ready reserved) as typed.
 pose proof (ArithmeticFusedFutureTypingDepth.original_fact _ _ _ _ _ ready nf) as normal.
 rewrite ArithmeticFusedFutureFamilyInstance.same_result.
 eapply (concrete G s1 w v1 kind code A);[exact hw|exact hm|exact fund|exact ready|
  exact (ArithmeticFusedFutureFamilyInstance.stored _ _ _ _ _ _ _ _ _ _ state)|exact small|
  field state|exact (ArithmeticFusedFutureFamilyInstance.window _ _ _ _ _ _ _ _ _ _ common state)|
  exact paid|exact typed|exact normal].
Defined.
Definition leaf G s k0 n0 w e Z k C kind code A
 (hw:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s))
 (hm:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s)))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (common:derives G (ArithmeticFusedFutureFamilyInstance.common s k0 n0))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (classifier s)) w))
 (paid:derives G (Le (ArithmeticFusedEnvironmentWidth.limit (bound s)) (price s)))
 (ty:derives G (typing (origin s) k C (unary (ArithmeticTypingLeafSteps.tag kind) code) A)):
 derives G (ArithmeticFusedFutureFrameFamily.spec (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z)
  k C (unary (ArithmeticTypingLeafSteps.tag kind) code) A).
Proof.
 apply ArithmeticFusedFutureFamilyActions.introduce;intros J f move a bounds state normal.
 rewrite ArithmeticFusedFutureFamilyInstance.family_ren in state,normal|-*.
 rewrite ArithmeticArgumentPruning.unary_rename in normal|-*.
 eapply leaf_at.
 - change (rn f (width s)=ArithmeticFusedFutureLiftedBudget.width (rn f w) (rn f (duration s))).
   rewrite hw,ArithmeticFusedFutureLiftedBudget.width_ren;reflexivity.
 - change (rn f (bound s)=ArithmeticFusedFutureMapChoice.visible (rn f (width s)) (rn f (duration s))).
   rewrite hm,ArithmeticFusedFutureMapChoice.visible_ren;reflexivity.
 - pose proof (move _ mo) as h;rewrite conditions_rename in h;exact h.
 - pose proof (move _ fund) as h;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in h;exact h.
 - pose proof (move _ common) as h;rewrite ArithmeticFusedFutureFamilyInstance.common_ren in h;exact h.
 - pose proof (move _ small) as h;cbn [rename_formula] in h;rewrite floor_ren,class_ren in h;exact h.
 - pose proof (move _ paid) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in h;exact h.
 - pose proof (move _ ty) as h;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - exact state.
 - exact normal.
Defined.
End ArithmeticFusedFutureFamilyLeaves.
Print Assumptions ArithmeticFusedFutureFamilyLeaves.leaf_at.
Print Assumptions ArithmeticFusedFutureFamilyLeaves.leaf.
