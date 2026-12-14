(** Original source rows carry the bounded slot-aware origin at the prepaid physical grade. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedMemoryFamily ArithmeticFusedIndexedMemoryResult ArithmeticFusedPrepaidBudgetScale ArithmeticFusedMemorySource ArithmeticFusedStagedSource ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticClauseRenaming ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticFusedZeroFrameSyntax ArithmeticRetainedLambdaMemory
 ArithmeticRetainedLambdaMemoryReturn ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureFamilyActions
 ArithmeticFusedGradedLookup ArithmeticFusedGradedFamily ArithmeticFusedMemoryResult ArithmeticTypedFamilyInvariant
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyInstance ArithmeticFusedGradedFamilyRoot
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureSourceMemory ArithmeticFusedGradedFunding
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedEnvironmentWidth.

Module ArithmeticFusedIndexedMemoryFamily.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module M:=ArithmeticFusedGradedFamily.ArithmeticFusedGradedFamily.
Module IR:=ArithmeticFusedIndexedMemoryResult.ArithmeticFusedIndexedMemoryResult.
Import ArithmeticFusedMemoryFamily.ArithmeticFusedMemoryFamily.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.

Local Abbreviation fixed P:=(M.F.fixed (frame P)).
Local Abbreviation local P a k C:=(M.F.local (frame P) a k C).
Local Abbreviation worlds P:=(M.F.worlds (frame P)).
Definition point P (a:nat->term) k C t A u V:=IR.point (observer P) (M.F.source_prefix (frame P))
 (a 8) (local P a k C) (worlds P) (M.seed (graded P)) (M.grade (graded P)) t A u V.
Definition result P (a:nat->term) k C t A:=IR.result (observer P) (M.F.source_prefix (frame P))
 (a 8) (local P a k C) (worlds P) (IR.E.width (fixed P)) (M.seed (graded P)) (M.grade (graded P)) t A.
Definition response P a k C t A:=Imp (state P a k C) (Imp (M.F.normal (frame P) k t) (result P a k C t A)).
Definition spec P k C t A:=alls 16 (M.F.box (frame P)) (response (lift 16 P) Var (up 16 k) (up 16 C) (up 16 t) (up 16 A)).

Lemma response_ren P a k C t A f:rename_formula f (response P a k C t A)=
 response (ren f P) (fun i=>rn f (a i)) (rn f k) (rn f C) (rn f t) (rn f A).
Proof. unfold response,result;cbn [rename_formula];rewrite state_ren,ArithmeticFusedFutureFamilyActions.normal_ren,
 IR.result_ren,ArithmeticFusedFutureFamilyActions.local_ren,ArithmeticFusedFutureFamilyActions.worlds_ren;reflexivity. Qed.
Lemma response_sub P a k C t A f:subst_formula f (response P a k C t A)=
 response (sub f P) (fun i=>sb f (a i)) (sb f k) (sb f C) (sb f t) (sb f A).
Proof. unfold response,result;cbn [subst_formula];rewrite state_sub,ArithmeticFusedFutureFamilyActions.normal_sub,
 IR.result_sub,ArithmeticFusedFutureFamilyActions.local_sub,ArithmeticFusedFutureFamilyActions.worlds_sub;reflexivity. Qed.
Lemma spec_ren P k C t A f:rename_formula f (spec P k C t A)=spec (ren f P) (rn f k) (rn f C) (rn f t) (rn f A).
Proof. unfold spec;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,response_ren,lift_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma spec_sub P k C t A f:subst_formula f (spec P k C t A)=spec (sub f P) (sb f k) (sb f C) (sb f t) (sb f A).
Proof. unfold spec;rewrite ArithmeticUniversalBlocks.block_subst,response_sub,lift_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma spec_bounded P k C t A:bounded (spec P k C t A).
Proof. apply alls_bounded,bounded_imp;[apply state_bounded|apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply IR.result_bounded]]. Qed.
Definition introduce G P k C t A
 (step:forall J f,(forall X,derives G X->derives J (rename_formula f X))->forall a,
  (forall i,i<16->derives J (Le (a i) (M.F.box (frame (ren f P)))))->
  derives J (state (ren f P) a (rn f k) (rn f C))->
  derives J (M.F.normal (frame (ren f P)) (rn f k) (rn f t))->
  derives J (result (ren f P) a (rn f k) (rn f C) (rn f t) (rn f A))):
 derives G (spec P k C t A).
Proof.
 unfold spec,response;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (step _ (fun i=>16+i)).
 - intros X h;apply under,under;exact (push 16 (M.F.box (frame P)) G _ h).
 - intros i hi;apply under,under;exact (ArithmeticClauseAssignments.variable_bound 16 (M.F.box (frame P)) G i hi).
 - apply under,here.
 - apply here.
Defined.
Definition use G P a k C t A (bound:forall i,i<16->derives G (Le (a i) (M.F.box (frame P))))
 (h:derives G (spec P k C t A)) (s:derives G (state P a k C)) (n:derives G (M.F.normal (frame P) k t)):
 derives G (result P a k C t A).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 16 G (M.F.box (frame P)) _ a bound h) as selected.
 rewrite response_sub,assign_family,!ArithmeticLocalAssignments.assign_up in selected.
 exact (imp_elim _ _ _ (imp_elim _ _ _ selected s) n).
Defined.
Section Physical.
Local Abbreviation family_at O s v w Z g:=(Family (ArithmeticFusedGradedFamilyRoot.family s v w Z g) O).
Local Abbreviation coords s v:=(ArithmeticFusedFutureFamilyInstance.coordinates (ArithmeticFusedFutureFrameEntries.physical s) v).
Local Abbreviation arity:=ArithmeticFusedFutureFrameEntries.arity.
Local Abbreviation domain:=ArithmeticFusedFutureFrameEntries.domain.
Variables (G:list formula) (O:ArithmeticHereditaryNormalSetup.parameters) (s:ArithmeticFusedFutureFrameEntries.setup)
 (v:ArithmeticFusedFutureFrameEntries.frame) (w Z:term) (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z).
Definition use_concrete g t A
 (ih:derives G (spec (family_at O s v w Z g) (arity v) (domain v) t A))
 (current:derives G (ArithmeticFusedGradedLookup.state (ArithmeticFusedFutureFrameEntries.target s)
   (ArithmeticFusedGradedFunding.seed s) g (ArithmeticFusedFutureFrameEntries.depth v) (ArithmeticFusedFutureFrameEntries.context v)))
 (mem:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (normal:derives G (M.F.normal (frame (family_at O s v w Z g)) (arity v) t)):
 derives G (IR.result O (ArithmeticFusedFutureFrameEntries.source s) (ArithmeticFusedFutureFrameEntries.tick v)
   (ArithmeticFusedFutureFrameEntries.local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
   (ArithmeticFusedEnvironmentWidth.limit (ArithmeticFusedFutureFrameEntries.bound s)) (ArithmeticFusedGradedFunding.seed s) g t A).
Proof. exact (use G (family_at O s v w Z g) (coords s v) (arity v) (domain v) t A
 (ArithmeticFusedFutureFamilyContext.fields ready) ih (collect G O s v w Z ready g current mem) normal). Defined.
End Physical.
Module I:=ArithmeticTypedFamilyInvariant.ArithmeticTypedFamilyInvariant.
Module D:=ArithmeticFusedStagedSource.ArithmeticFusedStagedSource.
Module S:=ArithmeticFusedMemorySource.ArithmeticFusedMemorySource.
Definition schema:I.signature.
Proof.
 refine {| I.schema_family:=family; I.schema_action:=action;
  I.schema_ext:=action_ext; I.schema_comp:=action_comp; I.schema_id:=action_id;
  I.schema_origin:=origin; I.schema_spec:=fun P=>spec (ArithmeticFusedPrepaidBudgetScale.physical P) |}.
 - reflexivity.
 - intros;apply spec_bounded.
 - intros;rewrite spec_ren,ArithmeticFusedPrepaidBudgetScale.physical_ren;reflexivity.
 - intros;rewrite spec_sub,ArithmeticFusedPrepaidBudgetScale.physical_sub;reflexivity.
Defined.
Definition observation:D.observation.
Proof.
 refine {| D.payload:=S.retained; D.move:=S.action;
  D.move_ext:=D.move_ext S.observation; D.move_comp:=D.move_comp S.observation;
  D.move_id:=D.move_id S.observation; D.result_schema:=schema;
  D.at_grade:=D.at_grade S.observation |};reflexivity.
Defined.
Definition rows:=D.rows observation.
Definition child:=D.child_within observation.
Definition original_typing:=D.original_typing observation.

End ArithmeticFusedIndexedMemoryFamily.
Print Assumptions ArithmeticFusedIndexedMemoryFamily.schema.
Print Assumptions ArithmeticFusedIndexedMemoryFamily.use_concrete.
