(** Guarded future typing for the actual retained environment witnesses.
    The preselected observer pays the variable-recovery reserve. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticJointApplicationBounds ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticFusedEnvironmentWidth ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedEnvironmentComparison
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice ArithmeticScopePolynomialRecovery
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFrameEntry ArithmeticFusedFutureSupportedValue ArithmeticFusedFutureGuardedSupport
 ArithmeticFusedFutureGuardedWorld.
Module ArithmeticFusedFutureGuardedFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition worlds s v:=ArithmeticFusedFutureGuardedWorld.Parameters (target s) (target_depth v) (remaining v)
 (ArithmeticFusedEnvironmentWidth.limit (bound s)).
Definition row s v i A u V:=ArithmeticSupportedEnvironmentSyntax.value_for true (source s) (target s) (physical s) (storage v)
 (Succ Zero) (source_depth v) (original_ctx s) (target_depth v) (original_target s) (passed v) (depth v) (context v) (env v) i A u V.
Lemma worlds_ren s v f:ArithmeticFusedFutureGuardedWorld.ren f (worlds s v)=worlds (move_setup f s) (move_frame f v).
Proof. unfold worlds,ArithmeticFusedFutureGuardedWorld.ren;
 cbn [ArithmeticFusedFutureGuardedWorld.core ArithmeticFusedFutureGuardedWorld.root ArithmeticFusedFutureGuardedWorld.reach ArithmeticFusedFutureGuardedWorld.price];
 rewrite target_ren,ArithmeticFusedEnvironmentWidth.limit_ren;reflexivity. Qed.
Lemma row_ren s v i A u V f:rename_formula f (row s v i A u V)=row (move_setup f s) (move_frame f v)
 (rename_term f i) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. unfold row;rewrite (ArithmeticSupportedEnvironmentSyntax.value_rename_for true),source_ren,target_ren;reflexivity. Qed.
Definition scope_price s:=ArithmeticFusedFutureObserverChoice.scope_head (width s) (duration s)
 (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s)).
Definition variable_room G s v (H:derives G (start s v)):
 derives G (Le (ArithmeticScopePolynomialRecovery.capacity (scope_price s)) (ArithmeticTypingOffsetParameters.scope_bound (target s))).
Proof.
 assert (hp:derives G (ArithmeticTypingOffsetSetup.conditions (target s))) by
  (field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ H))))).
 eapply transitive;[|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ hp)].
 apply ArithmeticFusedFutureObserverChoice.scope_input.
Defined.
Definition at_sum G s v i A u V (H:derives G (start s v)) (R:derives G (row s v i A u V)):
 derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (Add (target_depth v) (passed v)) (context v) u V).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))) as frame.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame)))) as prefix.
 assert (hu:derives G (ArithmeticTypedEnvironmentSyntax.get (physical s) (env v) i u)) by (field R).
 assert (hv:derives G (ArithmeticTypedEnvironmentSyntax.replaced (physical s) (Succ Zero) (depth v) (env v) A V)) by (field R).
 pose proof (ArithmeticFusedFutureFrameEntry.support_start G (origin s) (physical s) (worker s) (tables s)
  (original_ctx s) (original_target s) (width s) (bound s) (price s) (duration s)
  (tick v) (cost v) (clock v) (source_depth v) (target_depth v) (passed v) (arity v) (domain v) (depth v) (context v) (remaining v)
  (and_left _ _ _ H) frame ltac:(field H) ltac:(field H) ltac:(field H) u V
  (ArithmeticJointApplicationBounds.worker_field _ (physical s) ArithmeticHereditaryProgram.EnvGet [env v;i;u] 2 hu)
  (ArithmeticJointApplicationBounds.worker_field _ (physical s) ArithmeticHereditaryProgram.Replace [Succ Zero;depth v;env v;A;V] 4 hv)) as ready.
 eapply (ArithmeticFusedFutureGuardedSupport.retained _ (target s) (interpretation s)
  (target_depth v) (original_target s) (passed v) (context v) (depth v) (remaining v)
  (ArithmeticFusedFutureObserverChoice.context_head (width s) (duration s)
   (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s)))
  (scope_price s) u V (storage v));[exact ready|field prefix|field R|exact (variable_room _ _ _ H)].
Defined.
Lemma parameters_inst P t:ArithmeticFusedFutureGuardedWorld.sub (replace_zero t) (ArithmeticFusedFutureGuardedWorld.ren Datatypes.S P)=P.
Proof. destruct P;unfold ArithmeticFusedFutureGuardedWorld.sub,ArithmeticFusedFutureGuardedWorld.ren;
 cbn [ArithmeticFusedFutureGuardedWorld.core ArithmeticFusedFutureGuardedWorld.root ArithmeticFusedFutureGuardedWorld.reach ArithmeticFusedFutureGuardedWorld.price];
 rewrite ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Definition all_depth G P n l D u V (eq:derives G (Eq n l)) (H:derives G (ArithmeticFusedFutureGuardedWorld.all P n D u V)):
 derives G (ArithmeticFusedFutureGuardedWorld.all P l D u V).
Proof. pose proof (eq_subst G n l (ArithmeticFusedFutureGuardedWorld.all (ArithmeticFusedFutureGuardedWorld.ren Datatypes.S P)
 (Var 0) (shift_term D) (shift_term u) (shift_term V))) as move.
 unfold inst in move;rewrite !ArithmeticFusedFutureGuardedWorld.all_sub,!parameters_inst,!instantiate_shift_term in move;
 cbn [subst_term replace_zero] in move;exact (move eq H).
Defined.
Definition value G s v i A u V (H:derives G (start s v)) (R:derives G (row s v i A u V)):
 derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (depth v) (context v) u V).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))) as frame.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame)))) as prefix.
 eapply all_depth;[apply symmetry;field prefix|exact (at_sum _ _ _ _ _ _ _ H R)].
Defined.
Definition ordinary_storage G s v (H:derives G (stored_for true s v)):derives G (stored s v).
Proof. eapply ArithmeticSupportedEnvironmentComparison.entries;exact H. Defined.
Definition point s v i A u V:=And (row s v i A u V)
 (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (depth v) (context v) u V).
Definition witness s v i A:=exists_block 2 (storage v)
 (point (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v) (up 2 i) (up 2 A) (Var 1) (Var 0)).
Lemma point_bounded s v i A u V:bounded (point s v i A u V).
Proof. apply bounded_and;[apply (ArithmeticSupportedEnvironmentSyntax.value_bounded_for true)|apply ArithmeticFusedFutureGuardedWorld.all_bounded]. Qed.
Lemma witness_bounded s v i A:bounded (witness s v i A).
Proof. apply exists_bounded,point_bounded. Qed.
Definition construct G s v i A (H:derives G (start s v)) (S:derives G (stored_for true s v))
 (bi:derives G (Le (Succ i) (arity v)))
 (lk:derives G (ArithmeticTypedEnvironmentSyntax.lookup (classifier s) (domain v) i A)):
 derives G (witness s v i A).
Proof.
 pose proof (ArithmeticSupportedEnvironmentSyntax.use_entries_for true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S bi lk) as found.
 pose proof (push 2 (storage v) G _ H) as hh;unfold raise in hh;rewrite start_ren in hh.
 unfold witness,ArithmeticSupportedEnvironmentSyntax.witness_for in *.
 eapply (ArithmeticBoundedBlockMapping.map_block 2 (storage v));[|exact found].
 match goal with |-derives (?a::?g) _=>pose proof (here g a) as r end.
 apply and_intro;[|eapply value;[apply under;exact hh|]];
 unfold row;rewrite <-source_ren,<-target_ren;exact r.
Defined.
End ArithmeticFusedFutureGuardedFrame.
Print Assumptions ArithmeticFusedFutureGuardedFrame.variable_room.
Print Assumptions ArithmeticFusedFutureGuardedFrame.value.
Print Assumptions ArithmeticFusedFutureGuardedFrame.ordinary_storage.
Print Assumptions ArithmeticFusedFutureGuardedFrame.construct.
