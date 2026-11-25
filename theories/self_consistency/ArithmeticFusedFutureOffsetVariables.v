(** An actual offset map of an identity contains only variables. The finite
    consecutive-variable table is constructed locally and then eliminated. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDigitSubstitution ArithmeticCallBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalEnvironmentBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentBridge
 ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetScopeOperations ArithmeticInterchangeCarrier ArithmeticOffsetEnvironmentTotality ArithmeticOffsetEnvironmentZero ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureEnvironmentStep ArithmeticFusedFutureOffsetEntries
 ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticVariableIdentity ArithmeticVariableEnvironmentShift ArithmeticVariableEnvironmentImages ArithmeticFusedSpineImages.
Module ArithmeticFusedFutureOffsetVariables.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureOffsetEntries.ArithmeticFusedFutureOffsetEntries.
Local Abbreviation K P:=(ArithmeticWorkerConstructionSetup.source (work P)).
Local Abbreviation out:=ArithmeticOffsetEnvironmentBridge.output.
Local Abbreviation lb:=ArithmeticOffsetEnvironmentSetup.map_bound.
Local Abbreviation identity P:=(ArithmeticHereditaryFacts.fact (worker_table (K P)) (Succ (worker_bound (K P))) ArithmeticHereditaryProgram.Identity [depth P;env P]).
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition limit P:=ArithmeticVariableEnvironmentProgram.query (Succ (Succ (syntax_bound (K P)))) (worker_bound (K P)).
Definition model P V:=ArithmeticVariableEnvironmentProgram.model (limit P) (syntax_table (K P)) (Succ (syntax_bound (K P))) V (Succ (limit P)).
Definition listed P V d F:=ArithmeticVariableEnvironmentProgram.fact V (Succ (limit P)) d F.
Definition start P V:=And (ArithmeticFusedFutureEnvironmentStep.fixed (work P) (maps P) (observer P) (budget P))
 (And (Le (height P) (ArithmeticOffsetEnvironmentSetup.base_bound (maps P)))
 (And (ArithmeticOffsetEnvironmentSyntax.source_scoped (maps P) (depth P) (arity P) (env P)) (And (identity P) (model P V)))).
Definition point P V d H:=Imp (out (maps P) d (depth P) (arity P) (env P) H) (listed P V d H).
Definition row P V d:=Imp (Le d (height P)) (BAll (lb (maps P)) (point (ren Datatypes.S P) (shift_term V) (shift_term d) (Var 0))).
Definition invariant P V:=row (ren Datatypes.S P) (shift_term V) (Var 0).
Lemma limit_ren P f:rename_term f (limit P)=limit (ren f P).
Proof. unfold limit;rewrite ArithmeticVariableEnvironmentProgram.query_rename;reflexivity. Qed.
Lemma limit_sub P f:subst_term f (limit P)=limit (sub f P).
Proof. unfold limit;rewrite ArithmeticVariableEnvironmentProgram.query_subst;reflexivity. Qed.
Lemma model_ren P V f:rename_formula f (model P V)=model (ren f P) (rename_term f V).
Proof. unfold model;rewrite ArithmeticVariableEnvironmentProgram.model_rename;cbn [rename_term];rewrite limit_ren;reflexivity. Qed.
Lemma listed_ren P V d H f:rename_formula f (listed P V d H)=listed (ren f P) (rename_term f V) (rename_term f d) (rename_term f H).
Proof. unfold listed;rewrite ArithmeticVariableEnvironmentProgram.fact_rename;cbn [rename_term];rewrite limit_ren;reflexivity. Qed.
Lemma listed_sub P V d H f:subst_formula f (listed P V d H)=listed (sub f P) (subst_term f V) (subst_term f d) (subst_term f H).
Proof. unfold listed;rewrite ArithmeticVariableEnvironmentProgram.fact_subst;cbn [subst_term];rewrite limit_sub;reflexivity. Qed.
Lemma start_ren P V f:rename_formula f (start P V)=start (ren f P) (rename_term f V).
Proof. unfold start,ArithmeticFusedFutureEnvironmentStep.fixed;cbn [rename_formula];rewrite ArithmeticWorkerConstructionSetup.conditions_rename,ArithmeticOffsetEnvironmentSetup.conditions_rename,ArithmeticOffsetEnvironmentCoherenceSyntax.cover_rename,ArithmeticFusedRankOneReplaySyntax.room_ren,ArithmeticOffsetEnvironmentSyntax.source_scoped_rename,ArithmeticHereditaryFacts.fact_rename,model_ren;reflexivity. Qed.
Lemma point_ren P V d H f:rename_formula f (point P V d H)=point (ren f P) (rename_term f V) (rename_term f d) (rename_term f H).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticOffsetEnvironmentBridge.output_rename,listed_ren;reflexivity. Qed.
Lemma point_sub P V d H f:subst_formula f (point P V d H)=point (sub f P) (subst_term f V) (subst_term f d) (subst_term f H).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticOffsetEnvironmentBridge.output_subst,listed_sub;reflexivity. Qed.
Lemma row_ren P V d f:rename_formula f (row P V d)=row (ren f P) (rename_term f V) (rename_term f d).
Proof. unfold row,BAll;cbn [rename_formula];rewrite point_ren,!rename_shift. change (ren (lift_rename f) (ren Datatypes.S P)) with (ren (ArithmeticClauseRenaming.lift_many 1 f) (lift 1 P));rewrite lift_ren;reflexivity. Qed.
Lemma row_sub P V d f:subst_formula f (row P V d)=row (sub f P) (subst_term f V) (subst_term f d).
Proof. unfold row,BAll;cbn [subst_formula];rewrite point_sub,!ArithmeticDigitSubstitution.lift_shift.
 change (sub (lift_subst f) (ren Datatypes.S P)) with (sub (ArithmeticGroundHornSyntax.lifts 1 f) (lift 1 P));rewrite lift_sub;reflexivity. Qed.
Lemma invariant_inst P V d:inst d (invariant P V)=row P V d.
Proof. unfold inst,invariant;rewrite row_sub,inst_frame,instantiate_shift_term;reflexivity. Qed.
Lemma invariant_next P V:subst_formula next_subst (invariant P V)=row (ren Datatypes.S P) (shift_term V) (Succ (Var 0)).
Proof. unfold invariant;rewrite row_sub,next_frame,next_shift;reflexivity. Qed.
Lemma row_bounded P V d:bounded (row P V d).
Proof. apply bounded_imp;[constructor|apply bounded_all,bounded_imp;[apply ArithmeticOffsetEnvironmentBridge.output_bounded|apply ArithmeticVariableEnvironmentProgram.fact_bounded]]. Qed.
Definition height_bound G P V (M:derives G (start P V)):derives G (Le (height P) (syntax_bound (K P))).
Proof.
 pose proof (and_left _ _ _ M) as R.
 assert (ML:derives G (ArithmeticOffsetEnvironmentSetup.conditions (maps P))) by (getH R).
 eapply transitive with (t:=ArithmeticOffsetEnvironmentSetup.base_bound (maps P));[getH M|].
 eapply transitive with (t:=ArithmeticOffsetEnvironmentSetup.offset_bound (maps P));
 [exact (ArithmeticOffsetScopeOperations.source_bound _ (ArithmeticOffsetEnvironmentSetup.offset_parameters (maps P)) _ (ArithmeticOffsetEnvironmentSetup.offset_cover _ _ ML))|].
 eapply transitive with (t:=ArithmeticOffsetEnvironmentSetup.completion_bound (maps P));[|getH R].
 apply ArithmeticInterchangeCarrier.carrier_bound;exact (ArithmeticOffsetShiftCoherenceSetup.completion_capacity _ _ (ArithmeticOffsetEnvironmentSetup.coherence _ _ ML)).
Defined.
Definition use_row G P V d H (I:derives G (row P V d)) (B:derives G (Le d (height P))) (E:derives G (out (maps P) d (depth P) (arity P) (env P) H)):
 derives G (listed P V d H).
Proof. pose proof (all_elim G _ H (imp_elim _ _ _ I B)) as Q. unfold inst in Q;cbn [subst_formula subst_term replace_zero] in Q;rewrite point_sub,inst_frame,!instantiate_shift_term in Q.
 exact (imp_elim _ _ _ (imp_elim _ _ _ Q (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ (maps P) d (env P) H 2 ltac:(getH E))) E). Defined.
Definition base_point G P V H (M:derives G (start P V)) (F:derives G (out (maps P) Zero (depth P) (arity P) (env P) H)):
 derives G (listed P V Zero H).
Proof.
 pose proof (and_left _ _ _ M) as R.
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ (work P) ltac:(getH R)) as MK.
 pose proof (ArithmeticOffsetEnvironmentZero.zero_identity _ (maps P) (env P) H ltac:(getH R) ltac:(getH F)) as EQ.
 assert (I:derives G (listed P V Zero (env P))).
 { eapply (ArithmeticVariableIdentity.from_bounds G (syntax_bound (K P)) (worker_bound (K P)) (limit P) (syntax_table (K P)) V (worker_table (K P)) (depth P) (env P));
   [exact (original_model _ _ MK)|getH M|exact (worker_model _ _ MK)|apply reflexive|exact (and_left _ _ _ (capacities _ _ MK))|getH M]. }
 eapply ArithmeticFactTransport.transport;[|exact I];split;[apply eq_reflexivity|split;[apply symmetry;exact EQ|exact tt]].
Defined.
Definition after_previous G P V d F H (M:derives G (start P V)) (I:derives G (row P V d)) (B:derives G (Le (Succ d) (height P)))
 (O:derives G (out (maps P) d (depth P) (arity P) (env P) F)) (N:derives G (out (maps P) (Succ d) (depth P) (arity P) (env P) H)):
 derives G (listed P V (Succ d) H).
Proof.
 pose proof (and_left _ _ _ M) as R.
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ (work P) ltac:(getH R)) as MK.
 pose proof (ArithmeticFusedFutureEnvironmentStep.step_shift _ (work P) (maps P) (observer P) (budget P) d (env P) F H R ltac:(getH O) ltac:(getH N)) as SH.
 eapply (ArithmeticVariableEnvironmentShift.shift_variables G (syntax_bound (K P)) (worker_bound (K P)) (limit P) (syntax_table (K P)) V (worker_table (K P)) d F H);
 [exact (original_model _ _ MK)|getH M|exact (worker_model _ _ MK)|apply reflexive| |exact (use_row _ _ _ _ _ I (ArithmeticCallBounds.forget_successor _ _ _ B) O)|exact SH].
 eapply transitive with (t:=syntax_bound (K P));[eapply transitive;[exact (ArithmeticCallBounds.forget_successor _ _ _ B)|exact (height_bound _ _ _ M)]|apply successor_right,reflexive].
Defined.
Definition next_point G P V d H (M:derives G (start P V)) (I:derives G (row P V d)) (B:derives G (Le (Succ d) (height P)))
 (N:derives G (out (maps P) (Succ d) (depth P) (arity P) (env P) H)):derives G (listed P V (Succ d) H).
Proof. pose proof (renaming _ _ Datatypes.S M) as PM;rewrite start_ren in PM. pose proof (renaming _ _ Datatypes.S I) as PI;rewrite row_ren in PI.
 pose proof (renaming _ _ Datatypes.S N) as PN;rewrite ArithmeticOffsetEnvironmentBridge.output_rename in PN. pose proof (renaming _ _ Datatypes.S B) as PB.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total G (maps P) d (depth P) (arity P) (env P) ltac:(getH (and_left _ _ _ M)) (transitive G d (height P) (ArithmeticOffsetEnvironmentSetup.base_bound (maps P)) (ArithmeticCallBounds.forget_successor _ _ _ B) ltac:(getH M)) ltac:(getH M))|].
 unfold shift_formula;rewrite listed_ren.
 eapply (after_previous _ (ren Datatypes.S P) (shift_term V) (shift_term d) (Var 0) (shift_term H));[apply under;exact PM|apply under;exact PI|apply under;exact PB|eapply and_right;apply here|apply under;exact PN].
Defined.
Definition base G P V (M:derives G (start P V)):derives G (row P V Zero).
Proof. pose proof (renaming _ _ Datatypes.S (under G (Le Zero (height P)) _ M)) as PM;rewrite start_ren in PM. apply imp_intro,all_intro,imp_intro,imp_intro.
 eapply (base_point _ (ren Datatypes.S P) (shift_term V) (Var 0));[apply under,under;exact PM|apply here].
Defined.
Definition advance G P V d (M:derives G (start P V)) (I:derives G (row P V d)):derives G (row P V (Succ d)).
Proof.
 pose proof (renaming _ _ Datatypes.S (under G (Le (Succ d) (height P)) _ M)) as PM;rewrite start_ren in PM.
 pose proof (renaming _ _ Datatypes.S (under G (Le (Succ d) (height P)) _ I)) as PI;rewrite row_ren in PI.
 pose proof (renaming _ _ Datatypes.S (here G (Le (Succ d) (height P)))) as PB.
 apply imp_intro,all_intro,imp_intro,imp_intro;eapply (next_point _ (ren Datatypes.S P) (shift_term V) (shift_term d) (Var 0));
 [apply under,under;exact PM|apply under,under;exact PI|apply under,under;exact PB|apply here].
Defined.
Definition all_depths G P V (M:derives G (start P V)):derives G (All (invariant P V)).
Proof. apply induct;[apply row_bounded|rewrite invariant_inst;exact (base _ _ _ M)|]. pose proof (renaming _ _ Datatypes.S M) as PM;rewrite start_ren in PM.
 apply all_intro,imp_intro;rewrite invariant_next;eapply advance;[apply under;exact PM|apply here].
Defined.
Definition at_depth G P V d H (M:derives G (start P V)) (B:derives G (Le d (height P))) (F:derives G (out (maps P) d (depth P) (arity P) (env P) H)):
 derives G (listed P V d H).
Proof. pose proof (all_elim _ _ d (all_depths _ _ _ M)) as I;rewrite invariant_inst in I;exact (use_row _ P V d H I B F). Defined.
Definition images G P V d H (M:derives G (start P V)) (B:derives G (Le d (height P)))
 (F:derives G (out (maps P) d (depth P) (arity P) (env P) H)):
 derives G (ArithmeticFusedSpineImages.images (K P) (arity P) H).
Proof.
 assert (MA:derives G (model P V)) by (getH M).
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ (work P) ltac:(getH (and_left _ _ _ M))) as MK.
 pose proof (worker_model _ _ MK) as MT.
 pose proof (at_depth _ _ _ _ _ M B F) as LI.
 pose proof (push 2 (worker_bound (K P)) G _ MA) as PM;unfold raise,model in PM;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PM.
 pose proof (push 2 (worker_bound (K P)) G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
 pose proof (push 2 (worker_bound (K P)) G _ LI) as PI;unfold raise,listed in PI;rewrite ArithmeticVariableEnvironmentProgram.fact_rename in PI.
 apply introduce,imp_intro,imp_intro.
 eapply (ArithmeticVariableEnvironmentImages.lookup _ (up 2 (syntax_bound (K P))) (up 2 (worker_bound (K P))) (up 2 (limit P))
 (up 2 (syntax_table (K P))) (up 2 V) (up 2 (worker_table (K P))) (up 2 H) (up 2 d) (Var 1) (Var 0));
 [relax PM|relax PT|relax PI|apply here].
Defined.
Definition seed P:=And (ArithmeticFusedFutureEnvironmentStep.fixed (work P) (maps P) (observer P) (budget P))
 (And (Le (height P) (ArithmeticOffsetEnvironmentSetup.base_bound (maps P)))
 (And (ArithmeticOffsetEnvironmentSyntax.source_scoped (maps P) (depth P) (arity P) (env P)) (identity P))).
Lemma seed_ren P f:rename_formula f (seed P)=seed (ren f P).
Proof. unfold seed,ArithmeticFusedFutureEnvironmentStep.fixed;cbn [rename_formula];rewrite ArithmeticWorkerConstructionSetup.conditions_rename,ArithmeticOffsetEnvironmentSetup.conditions_rename,ArithmeticOffsetEnvironmentCoherenceSyntax.cover_rename,ArithmeticFusedRankOneReplaySyntax.room_ren,ArithmeticOffsetEnvironmentSyntax.source_scoped_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Definition assemble G P V (M:derives G (seed P)) (MV:derives G (model P V)):derives G (start P V).
Proof. do 3 (apply and_intro;[getH M|]);apply and_intro;[getH M|exact MV]. Defined.
Definition construct G P d H (M:derives G (seed P)) (B:derives G (Le d (height P)))
 (F:derives G (out (maps P) d (depth P) (arity P) (env P) H)):
 derives G (ArithmeticFusedSpineImages.images (K P) (arity P) H).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite seed_ren in PM.
 pose proof (renaming _ _ Datatypes.S B) as PB.
 pose proof (renaming _ _ Datatypes.S F) as PF;rewrite ArithmeticOffsetEnvironmentBridge.output_rename in PF.
 eapply ex_elim;[exact (ArithmeticVariableEnvironmentProgram.exists_model G (limit P) (syntax_table (K P)) (Succ (syntax_bound (K P))) (Succ (limit P)))|].
 unfold shift_formula;rewrite ArithmeticFusedSpineImages.images_ren.
 eapply (images _ (ren Datatypes.S P) (Var 0) (shift_term d) (shift_term H));
 [eapply assemble;[apply under;exact PM|]|apply under;exact PB|apply under;exact PF].
 unfold model;rewrite <-limit_ren;eapply and_right;apply here.
Defined.
End ArithmeticFusedFutureOffsetVariables.
Print Assumptions ArithmeticFusedFutureOffsetVariables.at_depth.
Print Assumptions ArithmeticFusedFutureOffsetVariables.construct.
