(** The retained observer is fixed throughout a source induction. Each of the
    sixteen original coordinates has the same meaning in the graded frame
    and the source-memory query. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticClauseRenaming ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticFusedZeroFrameSyntax ArithmeticRetainedLambdaMemory
 ArithmeticRetainedLambdaMemoryReturn ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureFamilyActions
 ArithmeticFusedGradedLookup ArithmeticFusedGradedFamily ArithmeticFusedMemoryResult ArithmeticTypedFamilyInvariant
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyInstance ArithmeticFusedGradedFamilyRoot
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureSourceMemory ArithmeticFusedGradedFunding
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedEnvironmentWidth.

Module ArithmeticFusedMemoryFamily.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module M:=ArithmeticFusedGradedFamily.ArithmeticFusedGradedFamily.
Module MR:=ArithmeticFusedMemoryResult.ArithmeticFusedMemoryResult.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.

Record family:=Family { graded:M.family; observer:ArithmeticHereditaryNormalSetup.parameters }.
Definition frame P:=M.frame (graded P).
Definition origin P:=M.origin (graded P).
Definition action f P:=Family (M.action f (graded P)) (ArithmeticHereditaryNormalSetup.map_parameters f (observer P)).
Definition ren f:=action (rn f).
Definition sub f:=action (sb f).
Definition lift n:=ren (fun i=>n+i).
Lemma action_ext P f h (same:forall t,f t=h t):action f P=action h P.
Proof. unfold action;f_equal;[apply M.action_ext|apply ArithmeticHereditaryNormalSetup.map_parameters_ext];exact same. Qed.
Lemma action_comp P f h:action f (action h P)=action (fun t=>f (h t)) P.
Proof. unfold action;cbn [graded observer];rewrite M.action_comp,ArithmeticHereditaryNormalSetup.map_parameters_compose;reflexivity. Qed.
Lemma action_id P:action (fun t=>t) P=P.
Proof. destruct P;unfold action;cbn [graded observer];rewrite M.action_id,ArithmeticHereditaryNormalSetup.map_parameters_identity;reflexivity. Qed.
Lemma lift_ren n P f:ren (ArithmeticClauseRenaming.lift_many n f) (lift n P)=lift n (ren f P).
Proof. unfold lift,ren;rewrite !action_comp;apply action_ext;intro t;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma lift_sub n P f:sub (ArithmeticGroundHornSyntax.lifts n f) (lift n P)=lift n (sub f P).
Proof. unfold lift,ren,sub;rewrite !action_comp;apply action_ext;intro t;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma assign_family n P a:sub (ArithmeticLocalAssignments.assign n a) (lift n P)=P.
Proof. unfold lift,sub,ren;rewrite action_comp;rewrite <-(action_id P) at 2;apply action_ext;intro t;apply ArithmeticLocalAssignments.assign_up. Qed.

Local Abbreviation fixed P:=(M.F.fixed (frame P)).
Local Abbreviation local P a k C:=(M.F.local (frame P) a k C).
Local Abbreviation worlds P:=(M.F.worlds (frame P)).
Definition memory P (a:nat->term) k C:=ArithmeticRetainedLambdaMemory.entries (origin P) (observer P)
 (MR.E.prefixes (fixed P)) (ArithmeticFusedZeroFrameSyntax.worker a) (a 11)
 (MR.E.depth (fixed P)) (MR.E.context (fixed P)) (a 8) k C (a 14).
Definition state P a k C:=And (M.state (graded P) a k C) (memory P a k C).
Definition selective P (a:nat->term) k C t u V:=MR.selective (observer P) (M.F.source_prefix (frame P))
 (a 8) (local P a k C) t u V.
Definition point P (a:nat->term) k C t A u V:=MR.point (observer P) (M.F.source_prefix (frame P))
 (a 8) (local P a k C) (worlds P) (M.seed (graded P)) (M.grade (graded P)) t A u V.
Definition result P (a:nat->term) k C t A:=MR.result (observer P) (M.F.source_prefix (frame P))
 (a 8) (local P a k C) (worlds P) (MR.E.width (fixed P)) (M.seed (graded P)) (M.grade (graded P)) t A.
Definition response P a k C t A:=Imp (state P a k C) (Imp (M.F.normal (frame P) k t) (result P a k C t A)).
Definition spec P k C t A:=alls 16 (M.F.box (frame P)) (response (lift 16 P) Var (up 16 k) (up 16 C) (up 16 t) (up 16 A)).

Lemma state_ren P a k C f:rename_formula f (state P a k C)=
 state (ren f P) (fun i=>rn f (a i)) (rn f k) (rn f C).
Proof. unfold state,memory;cbn [rename_formula];rewrite M.state_ren,ArithmeticRetainedLambdaMemory.entries_ren;reflexivity. Qed.
Lemma state_sub P a k C f:subst_formula f (state P a k C)=
 state (sub f P) (fun i=>sb f (a i)) (sb f k) (sb f C).
Proof. unfold state,memory;cbn [subst_formula];rewrite M.state_sub,ArithmeticRetainedLambdaMemoryReturn.entries_sub;reflexivity. Qed.
Lemma response_ren P a k C t A f:rename_formula f (response P a k C t A)=
 response (ren f P) (fun i=>rn f (a i)) (rn f k) (rn f C) (rn f t) (rn f A).
Proof. unfold response,result;cbn [rename_formula];rewrite state_ren,ArithmeticFusedFutureFamilyActions.normal_ren,
 MR.result_ren,ArithmeticFusedFutureFamilyActions.local_ren,ArithmeticFusedFutureFamilyActions.worlds_ren;reflexivity. Qed.
Lemma response_sub P a k C t A f:subst_formula f (response P a k C t A)=
 response (sub f P) (fun i=>sb f (a i)) (sb f k) (sb f C) (sb f t) (sb f A).
Proof. unfold response,result;cbn [subst_formula];rewrite state_sub,ArithmeticFusedFutureFamilyActions.normal_sub,
 MR.result_sub,ArithmeticFusedFutureFamilyActions.local_sub,ArithmeticFusedFutureFamilyActions.worlds_sub;reflexivity. Qed.
Lemma spec_ren P k C t A f:rename_formula f (spec P k C t A)=spec (ren f P) (rn f k) (rn f C) (rn f t) (rn f A).
Proof. unfold spec;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,response_ren,lift_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma spec_sub P k C t A f:subst_formula f (spec P k C t A)=spec (sub f P) (sb f k) (sb f C) (sb f t) (sb f A).
Proof. unfold spec;rewrite ArithmeticUniversalBlocks.block_subst,response_sub,lift_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma state_bounded P a k C:bounded (state P a k C).
Proof. apply bounded_and;[apply bounded_and;[apply M.F.state_bounded|apply ArithmeticFusedGradedLookup.state_bounded]
 |apply ArithmeticRetainedLambdaMemory.entries_bounded]. Qed.
Lemma spec_bounded P k C t A:bounded (spec P k C t A).
Proof. apply alls_bounded,bounded_imp;[apply state_bounded|apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply MR.result_bounded]]. Qed.
Definition schema:ArithmeticTypedFamilyInvariant.signature.
Proof.
 refine {|ArithmeticTypedFamilyInvariant.schema_family:=family;
   ArithmeticTypedFamilyInvariant.schema_action:=action;
   ArithmeticTypedFamilyInvariant.schema_ext:=action_ext;
   ArithmeticTypedFamilyInvariant.schema_comp:=action_comp;
   ArithmeticTypedFamilyInvariant.schema_id:=action_id;
   ArithmeticTypedFamilyInvariant.schema_origin:=origin;
   ArithmeticTypedFamilyInvariant.schema_origin_action:=_;
   ArithmeticTypedFamilyInvariant.schema_spec:=spec;
   ArithmeticTypedFamilyInvariant.schema_bounded:=spec_bounded;
   ArithmeticTypedFamilyInvariant.schema_ren:=spec_ren;
   ArithmeticTypedFamilyInvariant.schema_sub:=spec_sub|}.
 intros;reflexivity.
Defined.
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
Lemma memory_at O s k0 n0 w e Z seed g a k C:
 memory (Family (M.Family (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z) seed g) O) a k C=
 ArithmeticFusedFutureSourceMemory.memory O (ArithmeticFusedFutureFamilyInstance.at_setup s a)
 (ArithmeticFusedFutureFamilyInstance.at_frame k0 n0 e a k C).
Proof. reflexivity. Qed.
Lemma memory_concrete O s v w Z g (aligned:ArithmeticFusedFutureFrameEntries.tick v=ArithmeticFusedFutureFrameEntries.passed v):
 memory (family_at O s v w Z g) (coords s v) (arity v) (domain v)=ArithmeticFusedFutureSourceMemory.memory O s v.
Proof.
 unfold ArithmeticFusedGradedFamilyRoot.family;rewrite memory_at,ArithmeticFusedFutureFamilyInstance.coordinates_setup,
   (ArithmeticFusedFutureFamilyInstance.coordinates_frame _ _ aligned);reflexivity.
Qed.
Variables (G:list formula) (O:ArithmeticHereditaryNormalSetup.parameters) (s:ArithmeticFusedFutureFrameEntries.setup)
 (v:ArithmeticFusedFutureFrameEntries.frame) (w Z:term) (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z).
Definition collect g
 (current:derives G (ArithmeticFusedGradedLookup.state (ArithmeticFusedFutureFrameEntries.target s)
   (ArithmeticFusedGradedFunding.seed s) g (ArithmeticFusedFutureFrameEntries.depth v) (ArithmeticFusedFutureFrameEntries.context v)))
 (mem:derives G (ArithmeticFusedFutureSourceMemory.memory O s v)):
 derives G (state (family_at O s v w Z g) (coords s v) (arity v) (domain v)).
Proof. apply and_intro;[exact (ArithmeticFusedGradedFamilyRoot.collect _ s v w Z ready g current)|
 rewrite memory_concrete by exact (ArithmeticFusedFutureFamilyContext.clock_eq ready);exact mem]. Defined.
Definition use_concrete g t A
 (ih:derives G (spec (family_at O s v w Z g) (arity v) (domain v) t A))
 (current:derives G (ArithmeticFusedGradedLookup.state (ArithmeticFusedFutureFrameEntries.target s)
   (ArithmeticFusedGradedFunding.seed s) g (ArithmeticFusedFutureFrameEntries.depth v) (ArithmeticFusedFutureFrameEntries.context v)))
 (mem:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (normal:derives G (M.F.normal (frame (family_at O s v w Z g)) (arity v) t)):
 derives G (MR.result O (ArithmeticFusedFutureFrameEntries.source s) (ArithmeticFusedFutureFrameEntries.tick v)
   (ArithmeticFusedFutureFrameEntries.local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
   (ArithmeticFusedEnvironmentWidth.limit (ArithmeticFusedFutureFrameEntries.bound s)) (ArithmeticFusedGradedFunding.seed s) g t A).
Proof. exact (use G (family_at O s v w Z g) (coords s v) (arity v) (domain v) t A
 (ArithmeticFusedFutureFamilyContext.fields ready) ih (collect g current mem) normal). Defined.
End Physical.
End ArithmeticFusedMemoryFamily.
Print Assumptions ArithmeticFusedMemoryFamily.schema.
Print Assumptions ArithmeticFusedMemoryFamily.introduce.
Print Assumptions ArithmeticFusedMemoryFamily.use.
Print Assumptions ArithmeticFusedMemoryFamily.use_concrete.
