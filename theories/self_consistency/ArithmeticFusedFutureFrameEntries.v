(** All future entries at the actual destination of a physical lift.
    A stored environment is queried in the source classifier's preselected
    table. Its newly constructed witnesses are re-bounded before re-entry. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticJointFrameSyntax
 ArithmeticSupportedEnvironmentSyntax ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureBinderActions ArithmeticFusedFutureCommonObserver ArithmeticFusedFutureSourceObserver ArithmeticFusedFutureFrameEntry ArithmeticFusedFutureLiftedReplay ArithmeticFusedFutureWorldEnvironment ArithmeticFusedEnvironmentWidth.
Module ArithmeticFusedFutureFrameEntries.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module A:=ArithmeticFusedFutureBinderActions.ArithmeticFusedFutureBinderActions.
Module S:=ArithmeticFusedFutureSourceObserver.ArithmeticFusedFutureSourceObserver.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module E:=ArithmeticSupportedEnvironmentSyntax.ArithmeticSupportedEnvironmentSyntax.
Module W:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module M:=ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation wf T C n D:=(fact T (Succ C) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Record setup:=Setup {origin:parameters;physical:parameters;worker:W.parameters;maps:M.parameters;tables:B.tables;
 src_graph:term; src_normal:term; src_worker:term; src_entries:term; src_maps:nat->term;
 original_ctx:term; original_target:term; width:term; bound:term; price:term; duration:term}.
Record frame:=Frame {tick:term; cost:term; clock:term; source_depth:term; target_depth:term; passed:term; arity:term; domain:term; depth:term; context:term; env:term; remaining:term; insertion:term; storage:term}.
Definition move_setup f s:=Setup (rename_parameters f (origin s)) (rename_parameters f (physical s)) (W.rename_parameters f (worker s)) (M.rename_parameters f (maps s)) (A.tables f (tables s))
 (rn f (src_graph s)) (rn f (src_normal s)) (rn f (src_worker s)) (rn f (src_entries s)) (fun i=>rn f (src_maps s i))
 (rn f (original_ctx s)) (rn f (original_target s)) (rn f (width s)) (rn f (bound s)) (rn f (price s)) (rn f (duration s)).
Definition move_frame f v:=Frame (rn f (tick v)) (rn f (cost v)) (rn f (clock v)) (rn f (source_depth v)) (rn f (target_depth v)) (rn f (passed v))
 (rn f (arity v)) (rn f (domain v)) (rn f (depth v)) (rn f (context v)) (rn f (env v)) (rn f (remaining v)) (rn f (insertion v)) (rn f (storage v)).
Definition source s:=B.source_prefix (origin s) (worker s) (original_ctx s) (original_target s) (duration s) (tables s).
Definition target s:=B.target_prefix (origin s) (worker s) (original_ctx s) (original_target s) (width s) (bound s) (price s) (duration s) (tables s).
Definition interpretation s:=B.high (origin s) (worker s) (original_ctx s) (original_target s) (width s) (bound s) (price s) (duration s) (tables s).
Definition independent s:=S.prefix (B.source (origin s)) (duration s) (src_graph s) (src_normal s) (src_maps s).
Definition classifier s:=ArithmeticFusedFutureCommonObserver.observer (independent s) Zero (src_worker s) (src_entries s).
Definition local s v:=F.Parameters (worker s) (maps s) (ArithmeticTypingOffsetReamount.at_amount (target s) (remaining v) (insertion v)) (classifier s) (interpretation s)
 (bound s) (ArithmeticFusedEnvironmentWidth.limit (bound s)) (arity v) (domain v) (depth v) (context v) (env v).
Definition start s v:=And (B.chosen (origin s) (worker s) (original_ctx s) (original_target s) (width s) (bound s) (price s) (duration s) (tables s))
 (And (ArithmeticTypingOffsetSetup.conditions (independent s)) (And (conditions (classifier s))
 (And (ArithmeticJointFrameSyntax.frame (source s) (target s) (physical s) (B.base (origin s) (worker s)) (B.logarithm (worker s) (original_ctx s) (original_target s)) (duration s) (tick v) (clock v) (cost v)
 (source_depth v) (original_ctx s) (target_depth v) (original_target s) (passed v) (arity v) (domain v) (depth v) (context v))
 (And (wf (src_normal s) (B.source (origin s)) (source_depth v) (original_ctx s)) (And (wf (src_normal s) (B.source (origin s)) (arity v) (domain v))
 (And (Le (target_depth v) (width s)) (And (Le (Add (passed v) (remaining v)) (duration s)) (And (fact (Q.scope_table (target s)) (Succ (Q.scope_bound (target s))) Context [target_depth v;original_target s])
 (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (W.source (worker s)) (bound s) (arity v) (domain v) (depth v) (env v)))))))))).
Definition stored_for retained s v:=E.entries_for retained (classifier s) (source s) (target s) (physical s) (storage v) one (source_depth v) (original_ctx s) (target_depth v) (original_target s)
 (passed v) (arity v) (domain v) (depth v) (context v) (env v).
Definition stored s v:=E.entries (classifier s) (source s) (target s) (physical s) (storage v) one (source_depth v) (original_ctx s) (target_depth v) (original_target s)
 (passed v) (arity v) (domain v) (depth v) (context v) (env v).
Definition cached_at s v i U:=E.witness (source s) (target s) (physical s) (storage v) one (source_depth v) (original_ctx s) (target_depth v) (original_target s)
 (passed v) (depth v) (context v) (env v) i U.
Lemma source_ren s f:Q.rename_parameters f (source s)=source (move_setup f s).
Proof. exact (A.source_ren (origin s) (worker s) (original_ctx s) (original_target s) (duration s) (tables s) f). Qed.
Lemma target_ren s f:Q.rename_parameters f (target s)=target (move_setup f s).
Proof. exact (A.target_ren (origin s) (worker s) (original_ctx s) (original_target s) (width s) (bound s) (price s) (duration s) (tables s) f). Qed.
Lemma independent_ren s f:Q.rename_parameters f (independent s)=independent (move_setup f s).
Proof. exact (S.prefix_ren (B.source (origin s)) (duration s) (src_graph s) (src_normal s) (src_maps s) f). Qed.
Lemma class_ren s f:rename_parameters f (classifier s)=classifier (move_setup f s).
Proof. unfold classifier;rewrite ArithmeticFusedFutureCommonObserver.obs_ren,independent_ren;reflexivity. Qed.
Lemma interp_ren s f:rename_parameters f (interpretation s)=interpretation (move_setup f s).
Proof. exact (A.high_ren (origin s) (worker s) (original_ctx s) (original_target s) (width s) (bound s) (price s) (duration s) (tables s) f). Qed.
Lemma local_ren s v f:F.ren f (local s v)=local (move_setup f s) (move_frame f v).
Proof. unfold F.ren,F.action,local;cbn [F.construction F.maps F.prefixes F.source F.target F.ceiling F.width F.arity F.domain F.depth F.context F.env].
 change (Q.map_parameters (rn f) _) with (Q.rename_parameters f (ArithmeticTypingOffsetReamount.at_amount (target s) (remaining v) (insertion v))).
 change (map_parameters (rn f) (classifier s)) with (rename_parameters f (classifier s)).
 change (map_parameters (rn f) (interpretation s)) with (rename_parameters f (interpretation s)).
 rewrite ArithmeticTypingOffsetReamount.at_amount_rename,target_ren,class_ren,interp_ren,ArithmeticFusedEnvironmentWidth.limit_ren;reflexivity. Qed.
Local Opaque B.source_prefix B.target_prefix B.high B.chosen B.base B.logarithm B.source source target independent classifier interpretation ArithmeticTypingOffsetSetup.conditions conditions ArithmeticJointFrameSyntax.frame fact ArithmeticFusedFutureLiftedReplay.input.
Local Abbreviation scope_ctx s n D:=(fact (Q.scope_table (target s)) (Succ (Q.scope_bound (target s))) Context [n;D]).
Lemma context_ren s n D f:rename_formula f (scope_ctx s n D)=scope_ctx (move_setup f s) (rn f n) (rn f D).
Proof. rewrite fact_rename,<-target_ren;reflexivity. Qed.
Lemma start_ren s v f:rename_formula f (start s v)=start (move_setup f s) (move_frame f v).
Proof. unfold start;cbn [rename_formula].
 rewrite A.choice_ren,ArithmeticTypingOffsetSetup.conditions_rename,conditions_rename,ArithmeticJointFrameSyntax.frame_rename,context_ren,!fact_rename.
 rewrite ArithmeticFusedFutureLiftedReplay.input_ren,independent_ren,class_ren,source_ren,target_ren,B.base_ren,B.log_ren;cbn [rename_term map]. rewrite B.source_ren. reflexivity. Qed.
Lemma stored_ren_for retained s v f:rename_formula f (stored_for retained s v)=stored_for retained (move_setup f s) (move_frame f v).
Proof. unfold stored_for;rewrite (E.entries_rename_for retained),class_ren,source_ren,target_ren;reflexivity. Qed.
Definition stored_ren := stored_ren_for false.
Local Transparent B.source_prefix B.target_prefix B.high B.base B.logarithm B.source source target independent classifier interpretation.
Definition row s v i U u V:=E.value (source s) (target s) (physical s) (storage v) one (source_depth v) (original_ctx s) (target_depth v) (original_target s)
 (passed v) (depth v) (context v) (env v) i U u V.
Definition raised G s v f i U u V
 (H:derives G (E.value (Q.rename_parameters f (source s)) (Q.rename_parameters f (target s)) (rename_parameters f (physical s)) (rn f (storage v)) one
 (rn f (source_depth v)) (rn f (original_ctx s)) (rn f (target_depth v)) (rn f (original_target s)) (rn f (passed v)) (rn f (depth v)) (rn f (context v)) (rn f (env v)) (rn f i) (rn f U) u V)):
 derives G (row (move_setup f s) (move_frame f v) (rn f i) (rn f U) u V).
Proof. rewrite source_ren,target_ren in H;exact H. Defined.
Definition read G s v i U (H:derives G (start s v)) (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (classifier s) (domain v) i U)) (cached:derives G (cached_at s v i U)):
 derives G (F.witness (local s v) i U).
Proof. pose (L:=storage v). pose (f:=fun i:nat=>2+i). pose proof (push 2 L G _ H) as HH;unfold raise in HH;rewrite start_ren in HH.
 pose proof (push 2 L G _ bi) as BB. pose proof (push 2 L G _ lk) as LL;unfold raise in LL;rewrite lookup_rename,class_ren in LL.
 eapply (eliminate 2 L);[|exact cached]. unfold raise;rewrite F.witness_ren,local_ren.
 pose (s1:=move_setup f s);pose (v1:=move_frame f v).
 eapply (ArithmeticFusedFutureFrameEntry.witness _ (origin s1) (physical s1) (worker s1) (maps s1) (tables s1) (original_ctx s1) (original_target s1) (width s1) (bound s1) (price s1) (duration s1)
 (src_graph s1) (src_normal s1) (src_worker s1) (src_entries s1) (src_maps s1) (tick v1) (cost v1) (clock v1) (source_depth v1) (target_depth v1)
 (passed v1) (arity v1) (domain v1) (depth v1) (context v1) (env v1) (remaining v1) (insertion v1) (rn f i) (rn f U) (storage v1)
 ltac:(apply under;field HH) ltac:(apply under;field HH) ltac:(apply under;field HH) ltac:(apply under;field HH)
 ltac:(apply under;field HH) ltac:(apply under;field HH) ltac:(apply under;field HH) ltac:(apply under;field HH)
 ltac:(apply under;field HH) (Var 1) (Var 0));[apply under;field HH|apply under;exact BB|apply under;exact LL|].
 exact (raised _ s v f i U (Var 1) (Var 0) (here _ _)).
Defined.
Definition entries G s v (H:derives G (start s v)) (T:derives G (stored s v)):derives G (F.entries (local s v)).
Proof. pose (L:=syntax_bound (classifier s)). pose proof (push 2 L G _ H) as HH;unfold raise in HH;rewrite start_ren in HH.
 pose proof (push 2 L G _ T) as TT;unfold raise in TT;rewrite stored_ren in TT. apply introduce,imp_intro,imp_intro.
 change (F.lift 2 (local s v)) with (F.ren (fun i:nat=>2+i) (local s v));rewrite local_ren.
 eapply read;[apply under,under;exact HH|apply under,here|apply here|]. eapply E.use_entries;[apply under,under;exact TT|apply under,here|apply here].
Defined.
End ArithmeticFusedFutureFrameEntries.
Print Assumptions ArithmeticFusedFutureFrameEntries.entries.
