(** Bounded source-induction state. Only the local worker, prefix depth,
    data and current contexts are universally rebound. The source typing
    table, classifier observer, terminal worker and target typing observer
    remain fixed across every structural branch. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedLiftModelActions ArithmeticTypedReplacementSyntax ArithmeticTypingOffsetParameters ArithmeticBinderPrefixes
 ArithmeticJointFrameSyntax ArithmeticJointWorkerState ArithmeticJointWorkerReserve ArithmeticJointWorkerHelpers ArithmeticJointWorkerIteration
 ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedLiftActions ArithmeticAffineIterationEnvelope ArithmeticTermTowerBounds ArithmeticNumericEnvelopes
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallSyntax ArithmeticPolynomialTermEnvelope ArithmeticEnvironmentLiftBudget
 ArithmeticFusedWorkerRow ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroReentry ArithmeticFusedZeroBinderPrice ArithmeticUniformRawReplacement
 ArithmeticJointApplicationBounds ArithmeticRawNormalRecoverySyntax.
Module ArithmeticFusedZeroFrameSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Record family:=Family {
 origin:parameters; classes:parameters; terminal:parameters; destination:parameters;
 source_prefix:ArithmeticTypingOffsetParameters.parameters; target_prefix:ArithmeticTypingOffsetParameters.parameters;
 base:term; logarithm:term; depth:term; entry_size:term; source_scope:term; source_context:term; target_scope:term; target_context:term; box:term}.
Definition map_family (f:term->term) P:=Family
 (map_parameters f (origin P)) (map_parameters f (classes P)) (map_parameters f (terminal P)) (map_parameters f (destination P))
 (ArithmeticTypingOffsetParameters.map_parameters f (source_prefix P)) (ArithmeticTypingOffsetParameters.map_parameters f (target_prefix P))
 (f (base P)) (f (logarithm P)) (f (depth P)) (f (entry_size P)) (f (source_scope P)) (f (source_context P)) (f (target_scope P)) (f (target_context P)) (f (box P)).
Definition rename_family f:=map_family (rename_term f).
Definition subst_family f:=map_family (subst_term f).
Definition up_family n:=rename_family (fun i=>n+i).
Lemma map_ext P f g (H:forall t,f t=g t):map_family f P=map_family g P.
Proof. destruct P;unfold map_family;cbn [origin classes terminal destination source_prefix target_prefix base logarithm depth entry_size source_scope source_context target_scope target_context box];
 repeat rewrite (map_parameters_ext _ f g H);repeat rewrite (ArithmeticTypingOffsetParameters.map_parameters_ext _ f g H);repeat rewrite H;reflexivity. Qed.
Lemma map_compose P f g:map_family f (map_family g P)=map_family (fun t=>f (g t)) P.
Proof. destruct P;unfold map_family;cbn [origin classes terminal destination source_prefix target_prefix base logarithm depth entry_size source_scope source_context target_scope target_context box];rewrite !map_parameters_compose,!ArithmeticTypingOffsetParameters.map_parameters_compose;reflexivity. Qed.
Lemma map_id P:map_family (fun t=>t) P=P.
Proof. destruct P;unfold map_family;cbn [origin classes terminal destination source_prefix target_prefix base logarithm depth entry_size source_scope source_context target_scope target_context box];rewrite !map_parameters_identity,!ArithmeticTypingOffsetParameters.map_parameters_identity;reflexivity. Qed.
Lemma family_shift P f:rename_family (lift_rename f) (rename_family Datatypes.S P)=rename_family Datatypes.S (rename_family f P).
Proof. unfold rename_family;rewrite !map_compose;apply map_ext;intro t;apply rename_shift. Qed.
Lemma family_inst P t:subst_family (replace_zero t) (rename_family Datatypes.S P)=P.
Proof. unfold subst_family,rename_family;rewrite map_compose;rewrite <-(map_id P) at 2;apply map_ext;apply ArithmeticEquality.instantiate_shift_term. Qed.
Lemma family_assign n P a:subst_family (ArithmeticLocalAssignments.assign n a) (up_family n P)=P.
Proof. unfold subst_family,up_family,rename_family;rewrite map_compose;rewrite <-(map_id P) at 2;apply map_ext;apply ArithmeticLocalAssignments.assign_up. Qed.
Lemma up_ren n P f:rename_family (lift_many n f) (up_family n P)=up_family n (rename_family f P).
Proof. unfold up_family,rename_family;rewrite !map_compose;apply map_ext;intro t;apply up_rename. Qed.
Lemma up_sub n P f:subst_family (ArithmeticGroundHornSyntax.lifts n f) (up_family n P)=up_family n (subst_family f P).
Proof. unfold up_family,rename_family,subst_family;rewrite !map_compose;apply map_ext;intro t;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Definition raw P:=ArithmeticFusedZeroBinderBudget.data (entry_size P) (depth P).
Definition width P:=ArithmeticUniformRawReplacement.size (raw P).
Definition worker (v:nat->term):=HereditaryNormalParameters (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7).
(** 8 local model fields, depth, current logarithm, data, witness bound,
    destination scope, destination context, and the simultaneous environment. *)
Definition state P (v:nat->term) k C:=And (ArithmeticJointFrameSyntax.frame (source_prefix P) (target_prefix P) (worker v)
 (base P) (logarithm P) (depth P) (v 8) (v 9) (v 10) (source_scope P) (source_context P) (target_scope P) (target_context P)
 (v 8) k C (v 12) (v 13))
 (And (conditions (worker v))
 (And (ArithmeticSupportedEnvironmentSyntax.environment (origin P) (source_prefix P) (target_prefix P) (worker v) (v 11) Zero
 (source_scope P) (source_context P) (target_scope P) (target_context P) (v 8) k C (v 12) (v 13) (v 14))
 (And (ArithmeticFusedZeroReentry.reserve (worker v) (raw P))
 (And (ArithmeticFusedZeroBinderBudget.profile (entry_size P) (v 8) (v 12) k (v 14))
 (And (Le (v 11) (ArithmeticJointWorkerReserve.data_limit (logarithm P) (depth P)))
 (ArithmeticFusedWorkerRow.wf (destination P) (v 12) (v 13))))))).
Definition result P k C t A n D E:=ArithmeticTypedReplacementSyntax.result (classes P) (destination P) (width P)
 (worker_bound (terminal P)) (worker_table (terminal P)) Zero k C n D E t A.
Definition response P (v:nat->term) k C t A:=Imp (state P v k C)
 (Imp (ArithmeticHereditaryNormalSyntax.normal (terminal P) k t) (result P k C t A (v 12) (v 13) (v 14))).
Definition spec P k C t A:=alls 15 (box P) (response (up_family 15 P) Var (up 15 k) (up 15 C) (up 15 t) (up 15 A)).
Lemma state_bounded P v k C:bounded (state P v k C).
Proof. unfold state;apply bounded_and;[apply ArithmeticJointFrameSyntax.frame_bounded|].
 apply bounded_and;[apply ArithmeticTypedLiftModelActions.normal_conditions_bounded|].
 apply bounded_and;[apply ArithmeticSupportedEnvironmentSyntax.environment_bounded|].
 apply bounded_and;[unfold ArithmeticFusedZeroReentry.reserve;repeat first [apply bounded_and|constructor]|].
 apply bounded_and;[unfold ArithmeticFusedZeroBinderBudget.profile,ArithmeticEnvironmentLiftBudget.result;
 repeat first [apply bounded_and|constructor]|].
 apply bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma response_bounded P v k C t A:bounded (response P v k C t A).
Proof. unfold response;apply bounded_imp;[apply state_bounded|apply bounded_imp;[apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticTypedReplacementSyntax.result_bounded]]. Qed.
Lemma spec_bounded P k C t A:bounded (spec P k C t A).
Proof. apply alls_bounded,response_bounded. Qed.
End ArithmeticFusedZeroFrameSyntax.
Print Assumptions ArithmeticFusedZeroFrameSyntax.spec_bounded.
