(** The bounded family is a view of the actual physical constructor data.
    Canonical frames use tick = passed literally; root initialization and
    a binder successor preserve this representation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetReamount ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedResult
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureInsertions ArithmeticFusedEnvironmentWidth
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyActions
 ArithmeticFormulaActions ArithmeticFusedFutureBinderActions.
Module ArithmeticFusedFutureFamilyInstance.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation worker_at:=ArithmeticFusedZeroFrameSyntax.worker.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition at_setup s a:=Setup (origin s) (worker_at a) (worker s) (maps s) (tables s)
 (src_graph s) (src_normal s) (src_worker s) (src_entries s) (src_maps s)
 (original_ctx s) (original_target s) (width s) (bound s) (price s) (duration s).
Definition at_frame k0 n0 e (a:nat->term) k C:=Frame (a 8) (a 10) (a 9) k0 n0 (a 8) k C (a 12) (a 13) (a 14) e (a 15) (a 11).
Definition family s k0 n0 w e Z:=ArithmeticFusedFutureFrameFamily.Family (origin s)
 (ArithmeticFusedFutureWorldEnvironment.Parameters (worker s) (maps s) (target s) (classifier s) (interpretation s)
  (bound s) (ArithmeticFusedEnvironmentWidth.limit (bound s)) k0 (original_ctx s) n0 (original_target s) Zero)
 (source s) (independent s) (ArithmeticFusedFutureBinderChoice.base (origin s) (worker s))
 (ArithmeticFusedFutureBinderChoice.logarithm (worker s) (original_ctx s) (original_target s)) (duration s) w e Z.
Definition common s k0 n0:=And
 (ArithmeticFusedFutureBinderChoice.chosen (origin s) (worker s) (original_ctx s) (original_target s)
  (width s) (bound s) (price s) (duration s) (tables s))
 (And (ArithmeticTypingOffsetSetup.conditions (independent s)) (And (conditions (classifier s))
 (And (fact (src_normal s) (Succ (ArithmeticFusedFutureBinderChoice.source (origin s)))
  (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [k0;original_ctx s])
 (And (Le n0 (width s)) (fact (ArithmeticTypingOffsetParameters.scope_table (target s))
  (Succ (ArithmeticTypingOffsetParameters.scope_bound (target s))) Context [n0;original_target s]))))).
Lemma family_ren s k0 n0 w e Z f:
 ArithmeticFusedFutureFrameFamily.ren f (family s k0 n0 w e Z)=
 family (move_setup f s) (rename_term f k0) (rename_term f n0)
  (rename_term f w) (rename_term f e) (rename_term f Z).
Proof.
 unfold family,ArithmeticFusedFutureFrameFamily.ren,ArithmeticFusedFutureFrameFamily.action,
  ArithmeticFusedFutureWorldEnvironment.action;
 cbn [ArithmeticFusedFutureFrameFamily.origin ArithmeticFusedFutureFrameFamily.fixed
  ArithmeticFusedFutureFrameFamily.source_prefix ArithmeticFusedFutureFrameFamily.independent
  ArithmeticFusedFutureFrameFamily.base ArithmeticFusedFutureFrameFamily.logarithm
  ArithmeticFusedFutureFrameFamily.horizon ArithmeticFusedFutureFrameFamily.entry_size
  ArithmeticFusedFutureFrameFamily.reach ArithmeticFusedFutureFrameFamily.box
  ArithmeticFusedFutureWorldEnvironment.action ArithmeticFusedFutureWorldEnvironment.construction
  ArithmeticFusedFutureWorldEnvironment.maps ArithmeticFusedFutureWorldEnvironment.prefixes
  ArithmeticFusedFutureWorldEnvironment.source ArithmeticFusedFutureWorldEnvironment.target
  ArithmeticFusedFutureWorldEnvironment.ceiling ArithmeticFusedFutureWorldEnvironment.width
  ArithmeticFusedFutureWorldEnvironment.arity ArithmeticFusedFutureWorldEnvironment.domain
  ArithmeticFusedFutureWorldEnvironment.depth ArithmeticFusedFutureWorldEnvironment.context
  ArithmeticFusedFutureWorldEnvironment.env].
 change (map_parameters (rename_term f) (classifier s)) with (rename_parameters f (classifier s)).
 change (map_parameters (rename_term f) (interpretation s)) with (rename_parameters f (interpretation s)).
 change (ArithmeticTypingOffsetParameters.map_parameters (rename_term f) (target s))
  with (ArithmeticTypingOffsetParameters.rename_parameters f (target s)).
 change (ArithmeticTypingOffsetParameters.map_parameters (rename_term f) (source s))
  with (ArithmeticTypingOffsetParameters.rename_parameters f (source s)).
 change (ArithmeticTypingOffsetParameters.map_parameters (rename_term f) (independent s))
  with (ArithmeticTypingOffsetParameters.rename_parameters f (independent s)).
 rewrite target_ren,source_ren,independent_ren,class_ren,interp_ren,
  ArithmeticFusedEnvironmentWidth.limit_ren,ArithmeticFusedFutureBinderChoice.base_ren,
  ArithmeticFusedFutureBinderChoice.log_ren;reflexivity.
Qed.
Lemma common_ren s k0 n0 f:rename_formula f (common s k0 n0)=
 common (move_setup f s) (rename_term f k0) (rename_term f n0).
Proof.
 unfold common;cbn [rename_formula].
 rewrite ArithmeticFusedFutureBinderActions.choice_ren,ArithmeticTypingOffsetSetup.conditions_rename,
  conditions_rename,!fact_rename,independent_ren,class_ren,<-target_ren.
 cbn [rename_term map];rewrite ArithmeticFusedFutureBinderChoice.source_ren;reflexivity.
Qed.
Definition fixed G s k0 n0 e a k C (h:derives G (start (at_setup s a) (at_frame k0 n0 e a k C))):
 derives G (common s k0 n0).
Proof. unfold common;repeat first [field h|apply and_intro]. Defined.
Definition collect G s k0 n0 w e Z a k C
 (h:derives G (start (at_setup s a) (at_frame k0 n0 e a k C)))
 (kept:derives G (stored_for true (at_setup s a) (at_frame k0 n0 e a k C)))
 (profile:derives G (ArithmeticFusedFutureLiftedBudget.state (ArithmeticWorkerConstructionSetup.source (worker s))
  (worker_at a) w (a 8) (a 12) k (a 14)))
 (window:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount (target s) e (a 15)))):
 derives G (ArithmeticFusedFutureFrameFamily.state (family s k0 n0 w e Z) a k C).
Proof.
 pose proof (ArithmeticTypingOffsetSetup.insertion_model _ _ window) as table.
 unfold ArithmeticFusedFutureFrameFamily.state;repeat first [exact kept|exact profile|exact table|field h|apply and_intro].
Defined.
Definition restore G s k0 n0 w e Z a k C (fixed:derives G (common s k0 n0))
 (state:derives G (ArithmeticFusedFutureFrameFamily.state (family s k0 n0 w e Z) a k C)):
 derives G (start (at_setup s a) (at_frame k0 n0 e a k C)).
Proof. unfold start;repeat first [field fixed|field state|apply and_intro]. Defined.
Definition stored G s k0 n0 w e Z a k C
 (state:derives G (ArithmeticFusedFutureFrameFamily.state (family s k0 n0 w e Z) a k C)):
 derives G (stored_for true (at_setup s a) (at_frame k0 n0 e a k C)).
Proof. field state. Defined.
Definition window G s k0 n0 w e Z a k C (fixed:derives G (common s k0 n0))
 (state:derives G (ArithmeticFusedFutureFrameFamily.state (family s k0 n0 w e Z) a k C)):
 derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount (target s) e (a 15))).
Proof.
 eapply ArithmeticTypingOffsetReamount.ready.
 - field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ fixed)))).
 - change (derives G (Le e (duration s)));eapply transitive;[apply ArithmeticDigitBounds.extend_left|field state].
 - field state.
Defined.
Lemma same_result s k0 n0 w e Z a k C t A:
 ArithmeticFusedFutureFrameFamily.result (family s k0 n0 w e Z) a k C t A=
 ArithmeticFusedFutureGuardedResult.result (local (at_setup s a) (at_frame k0 n0 e a k C))
 (ArithmeticFusedFutureGuardedFrame.worlds (at_setup s a) (at_frame k0 n0 e a k C))
 (ArithmeticFusedEnvironmentWidth.limit (bound s)) t A.
Proof. reflexivity. Qed.
Definition coordinates N v i:=match i with
 |0=>syntax_bound N|1=>normal_bound N|2=>worker_bound N|3=>entry_bound N
 |4=>syntax_table N|5=>normal_table N|6=>worker_table N|7=>entry_table N
 |8=>tick v|9=>clock v|10=>cost v|11=>storage v|12=>depth v|13=>context v
 |14=>env v|_=>insertion v end.
Lemma coordinates_worker N v:worker_at (coordinates N v)=N.
Proof. destruct N;reflexivity. Qed.
Lemma coordinates_setup s v:at_setup s (coordinates (physical s) v)=s.
Proof. unfold at_setup;rewrite coordinates_worker;destruct s;reflexivity. Qed.
Lemma coordinates_frame N v (aligned:tick v=passed v):
 at_frame (source_depth v) (target_depth v) (remaining v) (coordinates N v) (arity v) (domain v)=v.
Proof. destruct v;cbn [tick passed] in aligned;subst;reflexivity. Qed.
Definition collect_concrete G s v w Z (aligned:tick v=passed v)
 (h:derives G (start s v)) (kept:derives G (stored_for true s v))
 (profile:derives G (ArithmeticFusedFutureLiftedBudget.state (ArithmeticWorkerConstructionSetup.source (worker s))
  (physical s) w (passed v) (depth v) (arity v) (env v)))
 (window:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount (target s) (remaining v) (insertion v)))):
 derives G (ArithmeticFusedFutureFrameFamily.state (family s (source_depth v) (target_depth v) w (remaining v) Z)
  (coordinates (physical s) v) (arity v) (domain v)).
Proof.
 eapply collect.
 - rewrite coordinates_setup,coordinates_frame by exact aligned;exact h.
 - rewrite coordinates_setup,coordinates_frame by exact aligned;exact kept.
 - rewrite coordinates_worker;cbn [coordinates];rewrite aligned;exact profile.
 - exact window.
Defined.
Lemma concrete_result s v w Z t A:
 ArithmeticFusedFutureFrameFamily.result (family s (source_depth v) (target_depth v) w (remaining v) Z)
  (coordinates (physical s) v) (arity v) (domain v) t A=
 ArithmeticFusedFutureGuardedResult.result (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
  (ArithmeticFusedEnvironmentWidth.limit (bound s)) t A.
Proof. reflexivity. Qed.
Definition use_concrete G s v w Z t A (aligned:tick v=passed v)
 (bounds:forall i,i<16->derives G (Le (coordinates (physical s) v i) Z))
 (ih:derives G (ArithmeticFusedFutureFrameFamily.spec (family s (source_depth v) (target_depth v) w (remaining v) Z) (arity v) (domain v) t A))
 (h:derives G (start s v)) (kept:derives G (stored_for true s v))
 (profile:derives G (ArithmeticFusedFutureLiftedBudget.state (ArithmeticWorkerConstructionSetup.source (worker s))
  (physical s) w (passed v) (depth v) (arity v) (env v)))
 (window:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount (target s) (remaining v) (insertion v))))
 (nf:derives G (ArithmeticFusedFutureFrameFamily.normal (family s (source_depth v) (target_depth v) w (remaining v) Z) (arity v) t)):
 derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
  (ArithmeticFusedEnvironmentWidth.limit (bound s)) t A).
Proof.
 rewrite <-concrete_result with (w:=w) (Z:=Z).
 exact (ArithmeticFusedFutureFamilyActions.use G (family s (source_depth v) (target_depth v) w (remaining v) Z)
  (coordinates (physical s) v) (arity v) (domain v) t A bounds ih
  (collect_concrete _ _ _ _ _ aligned h kept profile window) nf).
Defined.
End ArithmeticFusedFutureFamilyInstance.
Print Assumptions ArithmeticFusedFutureFamilyInstance.collect.
Print Assumptions ArithmeticFusedFutureFamilyInstance.restore.
Print Assumptions ArithmeticFusedFutureFamilyInstance.window.
Print Assumptions ArithmeticFusedFutureFamilyInstance.use_concrete.
