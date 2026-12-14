(** Normality of the mapped simultaneous environment, including when it has
    no entries. The induction uses the literal finite map at each offset. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDigitSubstitution ArithmeticCallBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryCarrier ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticModelCarrier ArithmeticFactTransport ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentBridge
 ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetEnvironmentTotality ArithmeticOffsetEnvironmentZero ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureEnvironmentStep ArithmeticFusedFutureOffsetEntries.
Module ArithmeticFusedFutureOffsetNormals.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureOffsetEntries.ArithmeticFusedFutureOffsetEntries.
Local Abbreviation K P:=(ArithmeticWorkerConstructionSetup.source (work P)).
Local Abbreviation normalenv:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation out:=ArithmeticOffsetEnvironmentBridge.output.
Local Abbreviation ms:=ArithmeticOffsetEnvironmentSyntax.mapped.
Local Abbreviation lb:=ArithmeticOffsetEnvironmentSetup.map_bound.
Local Abbreviation sb:=ArithmeticOffsetEnvironmentSetup.completion_bound.
Local Abbreviation wb:=ArithmeticOffsetEnvironmentSetup.target_bound.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition start P:=And (ArithmeticFusedFutureEnvironmentStep.fixed (work P) (maps P) (observer P) (budget P)) (And (Le (height P) (ArithmeticOffsetEnvironmentSetup.base_bound (maps P)))
 (And (ArithmeticOffsetEnvironmentSyntax.source_scoped (maps P) (depth P) (arity P) (env P)) (normalenv (K P) (depth P) (env P)))).
Definition point P d H:=Imp (out (maps P) d (depth P) (arity P) (env P) H) (normalenv (K P) (Add (depth P) d) H).
Definition row P d:=Imp (Le d (height P)) (BAll (lb (maps P)) (point (ren Datatypes.S P) (shift_term d) (Var 0))).
Definition invariant P:=row (ren Datatypes.S P) (Var 0).
Lemma start_ren P f:rename_formula f (start P)=start (ren f P).
Proof. unfold start,ArithmeticFusedFutureEnvironmentStep.fixed;cbn [rename_formula];rewrite ArithmeticWorkerConstructionSetup.conditions_rename,ArithmeticOffsetEnvironmentSetup.conditions_rename,ArithmeticOffsetEnvironmentCoherenceSyntax.cover_rename,ArithmeticFusedRankOneReplaySyntax.room_ren,ArithmeticOffsetEnvironmentSyntax.source_scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename;reflexivity. Qed.
Lemma point_ren P d H f:rename_formula f (point P d H)=point (ren f P) (rename_term f d) (rename_term f H).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticOffsetEnvironmentBridge.output_rename,ArithmeticHereditaryNormalSyntax.environment_rename;reflexivity. Qed.
Lemma point_sub P d H f:subst_formula f (point P d H)=point (sub f P) (subst_term f d) (subst_term f H).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticOffsetEnvironmentBridge.output_subst,ArithmeticHereditaryNormalSyntax.environment_subst;reflexivity. Qed.
Lemma row_ren P d f:rename_formula f (row P d)=row (ren f P) (rename_term f d).
Proof. unfold row,BAll;cbn [rename_formula];rewrite point_ren,!rename_shift. change (ren (lift_rename f) (ren Datatypes.S P)) with (ren (ArithmeticClauseRenaming.lift_many 1 f) (lift 1 P));rewrite lift_ren;reflexivity. Qed.
Lemma row_sub P d f:subst_formula f (row P d)=row (sub f P) (subst_term f d).
Proof. unfold row,BAll;cbn [subst_formula];rewrite point_sub,!ArithmeticDigitSubstitution.lift_shift.
 change (sub (lift_subst f) (ren Datatypes.S P)) with (sub (ArithmeticGroundHornSyntax.lifts 1 f) (lift 1 P));rewrite lift_sub;reflexivity. Qed.
Lemma invariant_inst P d:inst d (invariant P)=row P d.
Proof. unfold inst,invariant;rewrite row_sub,inst_frame;reflexivity. Qed.
Lemma invariant_next P:subst_formula next_subst (invariant P)=row (ren Datatypes.S P) (Succ (Var 0)).
Proof. unfold invariant;rewrite row_sub,next_frame;reflexivity. Qed.
Lemma row_bounded P d:bounded (row P d).
Proof. apply bounded_imp;[constructor|apply bounded_all,bounded_imp;[apply ArithmeticOffsetEnvironmentBridge.output_bounded|apply ArithmeticHereditaryNormalSyntax.environment_bounded]]. Qed.
Definition scope G P d H (M:derives G (start P)) (F:derives G (out (maps P) d (depth P) (arity P) (env P) H)):
 derives G (scoped (K P) (Add (depth P) d) (arity P) H).
Proof. pose (L:=maps P). pose proof (and_left _ _ _ M) as R.
 assert (ML:derives G (ArithmeticOffsetEnvironmentSetup.conditions L)) by (getH R).
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ (work P) ltac:(getH R)) as MK.
 eapply (ArithmeticHereditaryCarrier.two_model_fact G (wb L) (worker_bound (K P)) (sb L) (syntax_bound (K P)) (ArithmeticOffsetEnvironmentSetup.completion_table L) (syntax_table (K P))
 (ArithmeticOffsetEnvironmentSetup.target_table L) (worker_table (K P)) ArithmeticHereditaryProgram.EnvScope [Add (depth P) d;arity P;H]);
 [getH R|getH R|exact (ArithmeticOffsetShiftCoherenceSetup.completion_model _ _ (ArithmeticOffsetEnvironmentSetup.coherence _ _ ML))|exact (original_model _ _ MK)|exact (ArithmeticOffsetEnvironmentSetup.target_model _ _ ML)|exact (worker_model _ _ MK)|getH F].
Defined.
Definition use_row G P d H (I:derives G (row P d)) (B:derives G (Le d (height P))) (E:derives G (out (maps P) d (depth P) (arity P) (env P) H)):
 derives G (normalenv (K P) (Add (depth P) d) H).
Proof. pose proof (all_elim G _ H (imp_elim _ _ _ I B)) as Q. unfold inst in Q;cbn [subst_formula subst_term replace_zero] in Q;rewrite point_sub,inst_frame,!instantiate_shift_term in Q.
 exact (imp_elim _ _ _ (imp_elim _ _ _ Q (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ (maps P) d (env P) H 2 ltac:(getH E))) E). Defined.
Definition base_point G P H (M:derives G (start P)) (F:derives G (out (maps P) Zero (depth P) (arity P) (env P) H)):
 derives G (normalenv (K P) (Add (depth P) Zero) H).
Proof. pose proof (ArithmeticOffsetEnvironmentZero.zero_identity _ (maps P) (env P) H ltac:(getH (and_left _ _ _ M)) ltac:(getH F)) as EQ.
 eapply ArithmeticFactTransport.transport;[|getH M];split;[apply symmetry,arithmetic,addition_zero|split;[apply symmetry;exact EQ|exact tt]].
Defined.
Definition after_previous G P d F H (M:derives G (start P)) (I:derives G (row P d)) (B:derives G (Le (Succ d) (height P)))
 (O:derives G (out (maps P) d (depth P) (arity P) (env P) F)) (N:derives G (out (maps P) (Succ d) (depth P) (arity P) (env P) H)):
 derives G (normalenv (K P) (Add (depth P) (Succ d)) H).
Proof. pose proof (and_left _ _ _ M) as R. pose proof (scope _ P (Succ d) H M N) as SX.
 assert (S:derives G (scoped (K P) (Succ (Add (depth P) d)) (arity P) H)) by (eapply ArithmeticFactTransport.transport;[|exact SX];split;[apply arithmetic,addition_successor|do 2 (split;[apply eq_reflexivity|]);exact tt]).
 pose proof (ArithmeticFusedFutureEnvironmentStep.step_shift _ (work P) (maps P) (observer P) (budget P) d (env P) F H R ltac:(getH O) ltac:(getH N)) as SH.
 pose proof (ArithmeticFusedFutureEnvironmentStep.new_normal _ _ _ _ F H (ArithmeticWorkerConstructionSetup.source_conditions _ (work P) ltac:(getH R)) S (use_row _ _ _ _ I (ArithmeticCallBounds.forget_successor _ _ _ B) O) SH) as NE.
 eapply ArithmeticFactTransport.transport;[|exact NE];split;[apply symmetry,arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition next_point G P d H (M:derives G (start P)) (I:derives G (row P d)) (B:derives G (Le (Succ d) (height P)))
 (N:derives G (out (maps P) (Succ d) (depth P) (arity P) (env P) H)):derives G (normalenv (K P) (Add (depth P) (Succ d)) H).
Proof. pose proof (renaming _ _ Datatypes.S M) as PM;rewrite start_ren in PM. pose proof (renaming _ _ Datatypes.S I) as PI;rewrite row_ren in PI.
 pose proof (renaming _ _ Datatypes.S N) as PN;rewrite ArithmeticOffsetEnvironmentBridge.output_rename in PN. pose proof (renaming _ _ Datatypes.S B) as PB.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total G (maps P) d (depth P) (arity P) (env P) ltac:(getH (and_left _ _ _ M)) (transitive G d (height P) (ArithmeticOffsetEnvironmentSetup.base_bound (maps P)) (ArithmeticCallBounds.forget_successor _ _ _ B) ltac:(getH M)) ltac:(getH M))|].
 unfold shift_formula;rewrite ArithmeticHereditaryNormalSyntax.environment_rename.
 eapply (after_previous _ (ren Datatypes.S P) (shift_term d) (Var 0) (shift_term H));[apply under;exact PM|apply under;exact PI|apply under;exact PB|eapply and_right;apply here|apply under;exact PN].
Defined.
Definition base G P (M:derives G (start P)):derives G (row P Zero).
Proof. pose proof (renaming _ _ Datatypes.S (under G (Le Zero (height P)) _ M)) as PM;rewrite start_ren in PM. apply imp_intro,all_intro,imp_intro,imp_intro.
 eapply (base_point _ (ren Datatypes.S P) (Var 0));[apply under,under;exact PM|apply here].
Defined.
Definition advance G P d (M:derives G (start P)) (I:derives G (row P d)):derives G (row P (Succ d)).
Proof. pose (C:=Le (Succ d) (height P)::G).
 pose proof (renaming _ _ Datatypes.S (under G (Le (Succ d) (height P)) _ M)) as PM;rewrite start_ren in PM.
 pose proof (renaming _ _ Datatypes.S (under G (Le (Succ d) (height P)) _ I)) as PI;rewrite row_ren in PI.
 pose proof (renaming _ _ Datatypes.S (here G (Le (Succ d) (height P)))) as PB.
 apply imp_intro,all_intro,imp_intro,imp_intro;eapply (next_point _ (ren Datatypes.S P) (shift_term d) (Var 0));
 [apply under,under;exact PM|apply under,under;exact PI|apply under,under;exact PB|apply here].
Defined.
Definition all_depths G P (M:derives G (start P)):derives G (All (invariant P)).
Proof. apply induct;[apply row_bounded|rewrite invariant_inst;exact (base _ _ M)|]. pose proof (renaming _ _ Datatypes.S M) as PM;rewrite start_ren in PM.
 apply all_intro,imp_intro;rewrite invariant_next;eapply advance;[apply under;exact PM|apply here].
Defined.
Definition at_depth G P d H (M:derives G (start P)) (B:derives G (Le d (height P))) (F:derives G (out (maps P) d (depth P) (arity P) (env P) H)):
 derives G (And (scoped (K P) (Add (depth P) d) (arity P) H) (normalenv (K P) (Add (depth P) d) H)).
Proof. pose proof (all_elim _ _ d (all_depths _ _ M)) as I;rewrite invariant_inst in I;apply and_intro;[exact (scope _ P d H M F)|exact (use_row _ P d H I B F)]. Defined.
End ArithmeticFusedFutureOffsetNormals.
Print Assumptions ArithmeticFusedFutureOffsetNormals.at_depth.
