(** Formula actions and specialization for the sixteen-coordinate family. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticFormulaActions ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseAssignments
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedLiftModelActions
 ArithmeticCheckerFacts ArithmeticJointFrameSyntax ArithmeticSupportedEnvironmentSyntax ArithmeticFusedZeroFrameActions
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureLiftedReplay ArithmeticFusedFutureLiftedBudget
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedResult
 ArithmeticFusedFutureInsertions ArithmeticFusedFutureFrameFamily ArithmeticFusedClosureShiftPrice.
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticHereditaryProgram
 ArithmeticFusedZeroSelection ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroBinderPrice ArithmeticWorkerBodyRankOneResult
 ArithmeticFusedRankOneEnvironmentReplay ArithmeticFusedRankOneResetReplay ArithmeticFusedRankOneApplyReplay
 ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticEnvironmentLookupShiftConstruction ArithmeticPolynomialEnvironmentBounds
 ArithmeticUniformRawReplacement ArithmeticLiftedEnvironmentSyntax ArithmeticPairSquaring ArithmeticVariableListBounds
 ArithmeticScopePolynomialRecovery ArithmeticScopeCarrier ArithmeticJointApplicationBounds ArithmeticRawNormalRecoverySyntax
 ArithmeticFusedZeroReentry ArithmeticFusedWorkerStep ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Module ArithmeticFusedFutureFamilyActions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameFamily.ArithmeticFusedFutureFrameFamily.
Import ListNotations StructuralCodes.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Opaque conditions
 ArithmeticHereditaryNormalSyntax.environment ArithmeticTypedEnvironmentSyntax.scoped.
Local Lemma environment_price_sub w f:sb f (ArithmeticFusedRankOneEnvironmentReplay.cost w)=
 ArithmeticFusedRankOneEnvironmentReplay.cost (sb f w).
Proof.
 unfold ArithmeticFusedRankOneEnvironmentReplay.cost.
 cbn [ArithmeticFusedZeroSelection.sum fold_right subst_term].
 rewrite ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit_subst,
 ArithmeticEnvironmentLookupShiftConstruction.limit_subst,ArithmeticPolynomialEnvironmentBounds.original_subst,
 ArithmeticPolynomialEnvironmentBounds.worker_subst.
 unfold ArithmeticHereditaryProgram.query;rewrite !ArithmeticCallSyntax.invoke_subst.
 cbn [map subst_term];unfold ArithmeticFusedRankOneEnvironmentReplay.seed,ArithmeticFusedRankOneEnvironmentReplay.field.
 rewrite ArithmeticUniformRawReplacement.data_limit_subst,ArithmeticLiftedEnvironmentSyntax.lifted_subst.
 rewrite ArithmeticPairSquaring.square_subst;reflexivity.
Qed.
Local Lemma largest_sub w f:sb f (ArithmeticFusedRankOneResetReplay.largest w)=ArithmeticFusedRankOneResetReplay.largest (sb f w).
Proof. unfold ArithmeticFusedRankOneResetReplay.largest;rewrite ArithmeticContextInsertionSyntax.binary_subst,ArithmeticVariableListBounds.limit_subst;reflexivity. Qed.
Local Lemma width_sub w f:sb f (ArithmeticFusedRankOneResetReplay.width w)=ArithmeticFusedRankOneResetReplay.width (sb f w).
Proof. unfold ArithmeticFusedRankOneResetReplay.width;cbn [ArithmeticFusedZeroSelection.sum fold_right subst_term];rewrite largest_sub;reflexivity. Qed.
Local Lemma value_sub w f:sb f (ArithmeticFusedRankOneResetReplay.value w)=ArithmeticFusedRankOneResetReplay.value (sb f w).
Proof. unfold ArithmeticFusedRankOneResetReplay.value;rewrite ArithmeticUniformRawReplacement.size_subst,width_sub;reflexivity. Qed.
Local Lemma scope_sub w f:sb f (ArithmeticFusedZeroReentry.scope_limit w)=ArithmeticFusedZeroReentry.scope_limit (sb f w).
Proof. unfold ArithmeticFusedZeroReentry.scope_limit,ArithmeticFusedZeroReentry.size;
 rewrite ArithmeticCallSyntax.invoke_subst;cbn [map subst_term];rewrite ArithmeticUniformRawReplacement.size_subst;reflexivity. Qed.
Local Lemma reset_price_sub w f:sb f (ArithmeticFusedRankOneResetReplay.cost w)=ArithmeticFusedRankOneResetReplay.cost (sb f w).
Proof.
 unfold ArithmeticFusedRankOneResetReplay.cost;cbn [ArithmeticFusedZeroSelection.sum fold_right subst_term].
 rewrite ArithmeticVariableListBounds.limit_subst,ArithmeticScopePolynomialRecovery.capacity_subst,
 ArithmeticScopeCarrier.scope_limit_subst,ArithmeticJointApplicationBounds.limit_subst,
 ArithmeticRawNormalRecoverySyntax.limit_subst,scope_sub.
 unfold ArithmeticFusedWorkerStep.sub,ArithmeticHereditaryProgram.query;rewrite !ArithmeticCallSyntax.invoke_subst.
 cbn [map subst_term];rewrite !largest_sub,width_sub,value_sub;reflexivity.
Qed.
Local Lemma apply_price_sub w f:sb f (ArithmeticFusedRankOneApplyReplay.head w)=ArithmeticFusedRankOneApplyReplay.head (sb f w).
Proof. unfold ArithmeticFusedRankOneApplyReplay.head,ArithmeticHereditaryProgram.query;
 rewrite ArithmeticCallSyntax.invoke_subst;cbn [map subst_term];rewrite ArithmeticJointApplicationBounds.node_subst;reflexivity. Qed.
Local Lemma visible_sub w f:sb f (ArithmeticFusedRankOneReplaySyntax.visible w)=ArithmeticFusedRankOneReplaySyntax.visible (sb f w).
Proof. unfold ArithmeticFusedRankOneReplaySyntax.visible;apply ArithmeticFusedZeroBinderPrice.data_subst. Qed.
Local Lemma computed_sub w f:sb f (ArithmeticFusedRankOneReplaySyntax.computed w)=ArithmeticFusedRankOneReplaySyntax.computed (sb f w).
Proof. unfold ArithmeticFusedRankOneReplaySyntax.computed;rewrite ArithmeticWorkerBodyRankOneResult.code_subst,visible_sub;reflexivity. Qed.
Local Lemma sibling_sub w f:sb f (ArithmeticFusedRankOneReplaySyntax.sibling w)=ArithmeticFusedRankOneReplaySyntax.sibling (sb f w).
Proof. unfold ArithmeticFusedRankOneReplaySyntax.sibling;cbn [subst_term];rewrite visible_sub,computed_sub;reflexivity. Qed.
Lemma replay_price_sub m f:sb f (ArithmeticFusedRankOneReplaySyntax.cost m)=ArithmeticFusedRankOneReplaySyntax.cost (sb f m).
Proof.
 unfold ArithmeticFusedRankOneReplaySyntax.cost;cbn [ArithmeticFusedZeroSelection.sum fold_right subst_term].
 rewrite environment_price_sub,ArithmeticFusedClosureShiftPrice.cost_sub,width_sub,reset_price_sub,apply_price_sub,ArithmeticScopePolynomialRecovery.capacity_subst,
 ArithmeticScopeCarrier.scope_limit_subst.
 unfold ArithmeticHereditaryProgram.query;rewrite !ArithmeticCallSyntax.invoke_subst;
 cbn [map subst_term];rewrite visible_sub,sibling_sub,computed_sub;reflexivity.
Qed.
Local Opaque ArithmeticFusedRankOneReplaySyntax.cost.
Lemma room_sub O N m f:subst_formula f (ArithmeticFusedRankOneReplaySyntax.room O N m)=
 ArithmeticFusedRankOneReplaySyntax.room (subst_parameters f O) (subst_parameters f N) (sb f m).
Proof.
 unfold ArithmeticFusedRankOneReplaySyntax.room.
 cbn [subst_formula].
 rewrite !ArithmeticTypedLiftModelActions.normal_conditions_subst,replay_price_sub.
 reflexivity.
Qed.
Lemma replay_sub O N K m k C n E f:subst_formula f (ArithmeticFusedFutureLiftedReplay.input O N K m k C n E)=
 ArithmeticFusedFutureLiftedReplay.input (subst_parameters f O) (subst_parameters f N) (subst_parameters f K)
 (sb f m) (sb f k) (sb f C) (sb f n) (sb f E).
Proof. unfold ArithmeticFusedFutureLiftedReplay.input;cbn [subst_formula];rewrite room_sub,
 ArithmeticTypedLiftModelActions.normal_conditions_subst,ArithmeticCheckerFacts.fact_subst,
 ArithmeticTypedEnvironmentSyntax.scoped_subst,ArithmeticHereditaryNormalSyntax.environment_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma profile_ren K N w d n k E f:rename_formula f (ArithmeticFusedFutureLiftedBudget.state K N w d n k E)=
 ArithmeticFusedFutureLiftedBudget.state (rename_parameters f K) (rename_parameters f N) (rn f w) (rn f d) (rn f n) (rn f k) (rn f E).
Proof. unfold ArithmeticFusedFutureLiftedBudget.state,ArithmeticFusedFutureLiftedBudget.carries;cbn [rename_formula];
 rewrite ArithmeticFusedZeroFrameActions.profile_ren,ArithmeticTypedEnvironmentSyntax.scoped_rename,
 ArithmeticHereditaryNormalSyntax.environment_rename;reflexivity. Qed.
Lemma profile_sub K N w d n k E f:subst_formula f (ArithmeticFusedFutureLiftedBudget.state K N w d n k E)=
 ArithmeticFusedFutureLiftedBudget.state (subst_parameters f K) (subst_parameters f N) (sb f w) (sb f d) (sb f n) (sb f k) (sb f E).
Proof. unfold ArithmeticFusedFutureLiftedBudget.state,ArithmeticFusedFutureLiftedBudget.carries;cbn [subst_formula];
 rewrite ArithmeticFusedZeroFrameActions.profile_sub,ArithmeticTypedEnvironmentSyntax.scoped_subst,
 ArithmeticHereditaryNormalSyntax.environment_subst;reflexivity. Qed.
Local Opaque ArithmeticFusedFutureLiftedBudget.state.
Lemma state_ren P a k C f:rename_formula f (state P a k C)=state (ren f P) (fun i=>rn f (a i)) (rn f k) (rn f C).
Proof. unfold state;cbn [rename_formula];rewrite ArithmeticJointFrameSyntax.frame_rename,
 (ArithmeticSupportedEnvironmentSyntax.entries_rename_for true),profile_ren,ArithmeticCheckerFacts.fact_rename,
 ArithmeticFusedFutureLiftedReplay.input_ren,ArithmeticFusedFutureInsertions.table_ren;reflexivity. Qed.
Lemma state_sub P a k C f:subst_formula f (state P a k C)=state (sub f P) (fun i=>sb f (a i)) (sb f k) (sb f C).
Proof. unfold state;cbn [subst_formula];rewrite ArithmeticFusedZeroFrameActions.frame_sub,
 (ArithmeticSupportedEnvironmentSyntax.entries_subst_for true),profile_sub,ArithmeticCheckerFacts.fact_subst,
 replay_sub,ArithmeticFusedFutureInsertions.table_sub;reflexivity. Qed.
Lemma normal_ren P k t f:rename_formula f (normal P k t)=normal (ren f P) (rn f k) (rn f t).
Proof. apply ArithmeticCheckerFacts.fact_rename. Qed.
Lemma normal_sub P k t f:subst_formula f (normal P k t)=normal (sub f P) (sb f k) (sb f t).
Proof. apply ArithmeticCheckerFacts.fact_subst. Qed.
Lemma local_ren P a k C f:ArithmeticFusedFutureWorldEnvironment.ren f (local P a k C)=
 local (ren f P) (fun i=>rn f (a i)) (rn f k) (rn f C).
Proof. reflexivity. Qed.
Lemma local_sub P a k C f:ArithmeticFusedFutureWorldEnvironment.sub f (local P a k C)=
 local (sub f P) (fun i=>sb f (a i)) (sb f k) (sb f C).
Proof. reflexivity. Qed.
Lemma worlds_ren P f:ArithmeticFusedFutureGuardedWorld.ren f (worlds P)=worlds (ren f P).
Proof. reflexivity. Qed.
Lemma worlds_sub P f:ArithmeticFusedFutureGuardedWorld.sub f (worlds P)=worlds (sub f P).
Proof. reflexivity. Qed.
Lemma response_ren P a k C t A f:rename_formula f (response P a k C t A)=
 response (ren f P) (fun i=>rn f (a i)) (rn f k) (rn f C) (rn f t) (rn f A).
Proof. unfold response,result;cbn [rename_formula];rewrite state_ren,normal_ren,ArithmeticFusedFutureGuardedResult.result_ren,
 local_ren,worlds_ren;reflexivity. Qed.
Lemma response_sub P a k C t A f:subst_formula f (response P a k C t A)=
 response (sub f P) (fun i=>sb f (a i)) (sb f k) (sb f C) (sb f t) (sb f A).
Proof. unfold response,result;cbn [subst_formula];rewrite state_sub,normal_sub,ArithmeticFusedFutureGuardedResult.result_sub,
 local_sub,worlds_sub;reflexivity. Qed.
Lemma spec_ren P k C t A f:rename_formula f (spec P k C t A)=spec (ren f P) (rn f k) (rn f C) (rn f t) (rn f A).
Proof. unfold spec;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,response_ren,lift_ren,!up_rename;reflexivity. Qed.
Lemma spec_sub P k C t A f:subst_formula f (spec P k C t A)=spec (sub f P) (sb f k) (sb f C) (sb f t) (sb f A).
Proof. unfold spec;rewrite ArithmeticUniversalBlocks.block_subst,response_sub,lift_sub,!lifted_up;reflexivity. Qed.
Definition introduce G P k C t A
 (step:forall J f,(forall X,derives G X->derives J (rename_formula f X))->forall a,
  (forall i,i<16->derives J (Le (a i) (box (ren f P))))->
  derives J (state (ren f P) a (rn f k) (rn f C))->
  derives J (normal (ren f P) (rn f k) (rn f t))->
  derives J (result (ren f P) a (rn f k) (rn f C) (rn f t) (rn f A))):
 derives G (spec P k C t A).
Proof.
 unfold spec,response;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (step _ (fun i=>16+i)).
 - intros X h;apply under,under;exact (push 16 (box P) G _ h).
 - intros i hi;apply under,under;exact (ArithmeticClauseAssignments.variable_bound 16 (box P) G i hi).
 - apply under,here.
 - apply here.
Defined.
Definition use G P a k C t A (bound:forall i,i<16->derives G (Le (a i) (box P)))
 (h:derives G (spec P k C t A)) (s:derives G (state P a k C)) (n:derives G (normal P k t)):
 derives G (result P a k C t A).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 16 G (box P) _ a bound h) as selected.
 rewrite response_sub,assign_family,!assign_up in selected.
 exact (imp_elim _ _ _ (imp_elim _ _ _ selected s) n).
Defined.
End ArithmeticFusedFutureFamilyActions.
Print Assumptions ArithmeticFusedFutureFamilyActions.use.
