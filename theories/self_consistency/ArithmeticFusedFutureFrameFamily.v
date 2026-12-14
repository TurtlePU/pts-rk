(** The bounded family for ORIGINAL typing-table induction.  The sixteen
    changing coordinates are eight worker fields, tick, clock, data,
    storage, target depth/context, environment and insertion table.
    Source depth/context come from the typing row.  Both root contexts,
    all observers and the future range stay fixed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedLiftModelActions ArithmeticTypingOffsetParameters ArithmeticTypingOffsetReamount
 ArithmeticJointFrameSyntax ArithmeticSupportedEnvironmentSyntax ArithmeticFusedZeroFrameSyntax
 ArithmeticFusedZeroBinderBudget ArithmeticEnvironmentLiftBudget ArithmeticFusedRankOneReplaySyntax
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureLiftedReplay ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedResult
 ArithmeticFusedFutureInsertions.
Module ArithmeticFusedFutureFrameFamily.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Record family:=Family {
 origin:parameters; fixed:ArithmeticFusedFutureWorldEnvironment.parameters;
 source_prefix:ArithmeticTypingOffsetParameters.parameters; independent:ArithmeticTypingOffsetParameters.parameters;
 base:term; logarithm:term; horizon:term; entry_size:term; reach:term; box:term }.
Definition action f P:=Family (map_parameters f (origin P)) (ArithmeticFusedFutureWorldEnvironment.action f (fixed P))
 (ArithmeticTypingOffsetParameters.map_parameters f (source_prefix P)) (ArithmeticTypingOffsetParameters.map_parameters f (independent P))
 (f (base P)) (f (logarithm P)) (f (horizon P)) (f (entry_size P)) (f (reach P)) (f (box P)).
Definition ren f:=action (rename_term f).
Definition sub f:=action (subst_term f).
Definition lift n:=ren (fun i=>n+i).
Lemma action_ext P f g (h:forall t,f t=g t):action f P=action g P.
Proof. unfold action;f_equal;first [apply map_parameters_ext,h|
 apply ArithmeticFusedFutureWorldEnvironment.action_ext,h|apply ArithmeticTypingOffsetParameters.map_parameters_ext,h|apply h]. Qed.
Lemma action_comp P f g:action f (action g P)=action (fun t=>f (g t)) P.
Proof. unfold action;cbn [origin fixed source_prefix independent base logarithm horizon entry_size reach box];
 rewrite map_parameters_compose,ArithmeticFusedFutureWorldEnvironment.action_compose,!ArithmeticTypingOffsetParameters.map_parameters_compose;reflexivity. Qed.
Lemma action_id P:action (fun t=>t) P=P.
Proof. destruct P;unfold action;cbn [origin fixed source_prefix independent base logarithm horizon entry_size reach box];
 rewrite map_parameters_identity,ArithmeticFusedFutureWorldEnvironment.identity,!ArithmeticTypingOffsetParameters.map_parameters_identity;reflexivity. Qed.
Lemma lift_ren n P f:ren (lift_many n f) (lift n P)=lift n (ren f P).
Proof. unfold lift,ren;rewrite !action_comp;apply action_ext;intro t;apply up_rename. Qed.
Lemma lift_sub n P f:sub (lifts n f) (lift n P)=lift n (sub f P).
Proof. unfold lift,ren,sub;rewrite !action_comp;apply action_ext;intro t;apply lifted_up. Qed.
Lemma assign_family n P a:sub (assign n a) (lift n P)=P.
Proof. unfold lift,ren,sub;rewrite action_comp;rewrite <-(action_id P) at 2;apply action_ext;intro t;apply assign_up. Qed.
Lemma family_inst P t:sub (replace_zero t) (ren Datatypes.S P)=P.
Proof. unfold ren,sub;rewrite action_comp;rewrite <-(action_id P) at 2;apply action_ext;intro x;apply ArithmeticEquality.instantiate_shift_term. Qed.
Lemma family_shift P f:ren (lift_rename f) (ren Datatypes.S P)=ren Datatypes.S (ren f P).
Proof. unfold ren;rewrite !action_comp;apply action_ext;intro t;apply rename_shift. Qed.
Local Abbreviation worker:=ArithmeticFusedZeroFrameSyntax.worker.
Local Abbreviation prefixes P:=(ArithmeticFusedFutureWorldEnvironment.prefixes (fixed P)).
Local Abbreviation classes P:=(ArithmeticFusedFutureWorldEnvironment.source (fixed P)).
Local Abbreviation construction P:=(ArithmeticFusedFutureWorldEnvironment.construction (fixed P)).
Local Abbreviation K P:=(ArithmeticWorkerConstructionSetup.source (construction P)).
Local Abbreviation k0 P:=(ArithmeticFusedFutureWorldEnvironment.arity (fixed P)).
Local Abbreviation C0 P:=(ArithmeticFusedFutureWorldEnvironment.domain (fixed P)).
Local Abbreviation n0 P:=(ArithmeticFusedFutureWorldEnvironment.depth (fixed P)).
Local Abbreviation D0 P:=(ArithmeticFusedFutureWorldEnvironment.context (fixed P)).
Local Abbreviation ceiling P:=(ArithmeticFusedFutureWorldEnvironment.ceiling (fixed P)).
Local Abbreviation allowance P:=(ArithmeticFusedFutureWorldEnvironment.width (fixed P)).
Definition local P (a:nat->term) k C:=ArithmeticFusedFutureWorldEnvironment.Parameters (construction P)
 (ArithmeticFusedFutureWorldEnvironment.maps (fixed P)) (ArithmeticTypingOffsetReamount.at_amount (prefixes P) (reach P) (a 15))
 (classes P) (ArithmeticFusedFutureWorldEnvironment.target (fixed P)) (ceiling P) (allowance P) k C (a 12) (a 13) (a 14).
Definition worlds P:=ArithmeticFusedFutureGuardedWorld.Parameters (prefixes P) (n0 P) (reach P) (allowance P).
Definition normal P k t:=ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.src_aux (independent P))
 (Succ (ArithmeticTypingOffsetParameters.src_bound (independent P))) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [k;t].
Definition state P (a:nat->term) k C:=And
 (ArithmeticJointFrameSyntax.frame (source_prefix P) (prefixes P) (worker a) (base P) (logarithm P) (horizon P)
  (a 8) (a 9) (a 10) (k0 P) (C0 P) (n0 P) (D0 P) (a 8) k C (a 12) (a 13))
 (And (ArithmeticSupportedEnvironmentSyntax.entries_for true (classes P) (source_prefix P) (prefixes P) (worker a)
  (a 11) (Succ Zero) (k0 P) (C0 P) (n0 P) (D0 P) (a 8) k C (a 12) (a 13) (a 14))
 (And (ArithmeticFusedFutureLiftedBudget.state (K P) (worker a) (entry_size P) (a 8) (a 12) k (a 14))
 (And (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.src_aux (independent P))
  (Succ (ArithmeticTypingOffsetParameters.src_bound (independent P))) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [k;C])
 (And (Le (Add (a 8) (reach P)) (horizon P))
 (And (ArithmeticFusedFutureLiftedReplay.input (classes P) (worker a) (K P) (ceiling P) k C (a 12) (a 14))
 (ArithmeticFusedFutureInsertions.table (prefixes P) (reach P) (a 15))))))).
Definition result P a k C t A:=ArithmeticFusedFutureGuardedResult.result (local P a k C) (worlds P) (allowance P) t A.
Definition response P a k C t A:=Imp (state P a k C) (Imp (normal P k t) (result P a k C t A)).
Definition spec P k C t A:=alls 16 (box P) (response (lift 16 P) Var (up 16 k) (up 16 C) (up 16 t) (up 16 A)).
Lemma profile_bounded K N w d n k E:bounded (ArithmeticFusedFutureLiftedBudget.state K N w d n k E).
Proof. unfold ArithmeticFusedFutureLiftedBudget.state,ArithmeticFusedFutureLiftedBudget.carries,
 ArithmeticFusedZeroBinderBudget.profile,ArithmeticEnvironmentLiftBudget.result;
 repeat first [apply ArithmeticTypedEnvironmentSyntax.scoped_bounded|apply ArithmeticHereditaryNormalSyntax.environment_bounded|
 apply bounded_and|constructor]. Qed.
Lemma replay_bounded O N K m k C n E:bounded (ArithmeticFusedFutureLiftedReplay.input O N K m k C n E).
Proof. unfold ArithmeticFusedFutureLiftedReplay.input,ArithmeticFusedRankOneReplaySyntax.room;
 repeat first [apply ArithmeticTypedLiftModelActions.normal_conditions_bounded|apply ArithmeticCheckerFacts.fact_bounded|
 apply ArithmeticTypedEnvironmentSyntax.scoped_bounded|apply ArithmeticHereditaryNormalSyntax.environment_bounded|
 apply bounded_and|constructor]. Qed.
Lemma state_bounded P a k C:bounded (state P a k C).
Proof. unfold state;repeat first [apply ArithmeticJointFrameSyntax.frame_bounded|
 apply (ArithmeticSupportedEnvironmentSyntax.entries_bounded_for true)|apply profile_bounded|apply replay_bounded|
 apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticFusedFutureInsertions.table_bounded|apply bounded_and|constructor]. Qed.
Lemma response_bounded P a k C t A:bounded (response P a k C t A).
Proof. apply bounded_imp;[apply state_bounded|apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|
 apply ArithmeticFusedFutureGuardedResult.result_bounded]]. Qed.
Lemma spec_bounded P k C t A:bounded (spec P k C t A).
Proof. apply alls_bounded,response_bounded. Qed.
End ArithmeticFusedFutureFrameFamily.
Print Assumptions ArithmeticFusedFutureFrameFamily.spec_bounded.
