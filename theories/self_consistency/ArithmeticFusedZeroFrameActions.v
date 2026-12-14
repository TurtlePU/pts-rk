(** Logical actions and specialization for the arithmetical frame invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticGroundHornSyntax ArithmeticCallSyntax ArithmeticFiniteSetActions ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedLiftModelActions ArithmeticTypedReplacementSyntax ArithmeticTypingOffsetParameters ArithmeticJointFrameSyntax
 ArithmeticJointWorkerState ArithmeticJointWorkerReserve ArithmeticJointWorkerHelpers ArithmeticJointWorkerIteration ArithmeticSupportedLiftActions
 ArithmeticAffineIterationEnvelope ArithmeticTermTowerBounds ArithmeticPolynomialTermEnvelope ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBinderPrefixes
 ArithmeticEnvironmentLiftBudget ArithmeticFusedWorkerRow ArithmeticFusedZeroReentry ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroBinderPrice
 ArithmeticUniformRawReplacement ArithmeticJointApplicationBounds ArithmeticRawNormalRecoverySyntax ArithmeticHereditaryNormalSyntax ArithmeticSupportedEnvironmentSyntax
 ArithmeticNumericEnvelopes ArithmeticFusedZeroFrameSyntax ArithmeticLocalAssignments.
Module ArithmeticFusedZeroFrameActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Lemma rate_sub f:subst_term f ArithmeticJointWorkerIteration.rate=ArithmeticJointWorkerIteration.rate.
Proof. unfold ArithmeticJointWorkerIteration.rate,ArithmeticPolynomialTermEnvelope.affine_rate;apply ArithmeticCallSyntax.numeral_subst. Qed.
Lemma budget_sub b i f:subst_term f (ArithmeticJointWorkerIteration.budget b i)=ArithmeticJointWorkerIteration.budget (subst_term f b) (subst_term f i).
Proof. unfold ArithmeticJointWorkerIteration.budget;rewrite ArithmeticAffineIterationEnvelope.value_subst,rate_sub;reflexivity. Qed.
Lemma data_sub b h f:subst_term f (ArithmeticJointWorkerReserve.data_limit b h)=ArithmeticJointWorkerReserve.data_limit (subst_term f b) (subst_term f h).
Proof. unfold ArithmeticJointWorkerReserve.data_limit;cbn [subst_term];rewrite budget_sub;reflexivity. Qed.
Lemma helpers_sub B b h i N f:subst_formula f (ArithmeticJointWorkerReserve.helpers B b h i N)=
 ArithmeticJointWorkerReserve.helpers (subst_term f B) (subst_term f b) (subst_term f h) (subst_term f i) (subst_parameters f N).
Proof. unfold ArithmeticJointWorkerReserve.helpers,ArithmeticJointWorkerReserve.helper_limit,ArithmeticJointWorkerHelpers.reserve,
 ArithmeticJointWorkerReserve.increment;cbn [subst_formula subst_term];rewrite ArithmeticTermTowerBounds.iterate_subst,data_sub;reflexivity. Qed.
Lemma state_sub N B b h i L C f:subst_formula f (ArithmeticJointWorkerState.state N B b h i L C)=
 ArithmeticJointWorkerState.state (subst_parameters f N) (subst_term f B) (subst_term f b) (subst_term f h)
 (subst_term f i) (subst_term f L) (subst_term f C).
Proof. unfold ArithmeticJointWorkerState.state,ArithmeticPairEnvelope.envelope;cbn [subst_formula subst_term];
 rewrite budget_sub,helpers_sub;reflexivity. Qed.
Lemma frame_sub P Q N B b h i L C m Cb n Db d k E l F f:subst_formula f (ArithmeticJointFrameSyntax.frame P Q N B b h i L C m Cb n Db d k E l F)=
 ArithmeticJointFrameSyntax.frame (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q)
 (subst_parameters f N) (subst_term f B) (subst_term f b) (subst_term f h) (subst_term f i) (subst_term f L) (subst_term f C)
 (subst_term f m) (subst_term f Cb) (subst_term f n) (subst_term f Db) (subst_term f d) (subst_term f k) (subst_term f E)
 (subst_term f l) (subst_term f F).
Proof. unfold ArithmeticJointFrameSyntax.frame;cbn [subst_formula];rewrite state_sub,ArithmeticBinderPrefixes.state_subst;reflexivity. Qed.
Lemma reserve_sub N A f:subst_formula f (ArithmeticFusedZeroReentry.reserve N A)=ArithmeticFusedZeroReentry.reserve (subst_parameters f N) (subst_term f A).
Proof. unfold ArithmeticFusedZeroReentry.reserve,ArithmeticFusedZeroReentry.scope_limit,ArithmeticFusedZeroReentry.size;
 cbn [subst_formula];rewrite ArithmeticJointApplicationBounds.limit_subst,ArithmeticRawNormalRecoverySyntax.limit_subst,
 ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite ArithmeticUniformRawReplacement.size_subst;reflexivity. Qed.
Lemma profile_sub M d n k E f:subst_formula f (ArithmeticFusedZeroBinderBudget.profile M d n k E)=
 ArithmeticFusedZeroBinderBudget.profile (subst_term f M) (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold ArithmeticFusedZeroBinderBudget.profile;cbn [subst_formula subst_term];rewrite ArithmeticEnvironmentLiftBudget.result_subst;reflexivity. Qed.
Lemma profile_ren M d n k E f:rename_formula f (ArithmeticFusedZeroBinderBudget.profile M d n k E)=
 ArithmeticFusedZeroBinderBudget.profile (rename_term f M) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold ArithmeticFusedZeroBinderBudget.profile;cbn [rename_formula rename_term];rewrite ArithmeticEnvironmentLiftBudget.result_rename;reflexivity. Qed.
Lemma raw_ren P f:rename_term f (raw P)=raw (rename_family f P).
Proof. reflexivity. Qed.
Lemma raw_sub P f:subst_term f (raw P)=raw (subst_family f P).
Proof. unfold raw;rewrite ArithmeticFusedZeroBinderPrice.data_subst;reflexivity. Qed.
Lemma width_ren P f:rename_term f (width P)=width (rename_family f P).
Proof. unfold width;rewrite ArithmeticUniformRawReplacement.size_rename,raw_ren;reflexivity. Qed.
Lemma width_sub P f:subst_term f (width P)=width (subst_family f P).
Proof. unfold width;rewrite ArithmeticUniformRawReplacement.size_subst,raw_sub;reflexivity. Qed.
Lemma state_ren P v k C f:rename_formula f (state P v k C)=
 state (rename_family f P) (fun i=>rename_term f (v i)) (rename_term f k) (rename_term f C).
Proof. unfold state,ArithmeticFusedWorkerRow.wf;cbn [rename_formula];rewrite ArithmeticJointFrameSyntax.frame_rename,conditions_rename,
 ArithmeticSupportedEnvironmentSyntax.environment_rename,ArithmeticFusedZeroReentry.reserve_rename,raw_ren,
 profile_ren,ArithmeticSupportedLiftActions.data_limit_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma state_subst P v k C f:subst_formula f (state P v k C)=
 state (subst_family f P) (fun i=>subst_term f (v i)) (subst_term f k) (subst_term f C).
Proof. unfold state,ArithmeticFusedWorkerRow.wf;cbn [subst_formula];rewrite frame_sub,ArithmeticTypedLiftModelActions.normal_conditions_subst,
 ArithmeticSupportedEnvironmentSyntax.environment_subst,reserve_sub,raw_sub,profile_sub,data_sub,ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma response_ren P v k C t A f:rename_formula f (response P v k C t A)=
 response (rename_family f P) (fun i=>rename_term f (v i)) (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f A).
Proof. unfold response,result;cbn [rename_formula];rewrite state_ren,ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticTypedReplacementSyntax.result_rename,width_ren;reflexivity. Qed.
Lemma response_sub P v k C t A f:subst_formula f (response P v k C t A)=
 response (subst_family f P) (fun i=>subst_term f (v i)) (subst_term f k) (subst_term f C) (subst_term f t) (subst_term f A).
Proof. unfold response,result;cbn [subst_formula];rewrite state_subst,ArithmeticHereditaryNormalSyntax.normal_subst,
 ArithmeticTypedReplacementSyntax.result_subst,width_sub;reflexivity. Qed.
Lemma spec_ren P k C t A f:rename_formula f (spec P k C t A)=
 spec (rename_family f P) (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f A).
Proof. unfold spec;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,response_ren,up_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma spec_sub P k C t A f:subst_formula f (spec P k C t A)=
 spec (subst_family f P) (subst_term f k) (subst_term f C) (subst_term f t) (subst_term f A).
Proof. unfold spec;rewrite ArithmeticUniversalBlocks.block_subst,response_sub,up_sub,!lifted_up;reflexivity. Qed.
Definition use G P v k C t A (B:forall i,i<15->derives G (Le (v i) (box P))) (H:derives G (spec P k C t A))
 (R:derives G (state P v k C)) (N:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal P) k t)):
 derives G (result P k C t A (v 12) (v 13) (v 14)).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 15 G (box P) _ v B H) as F.
 rewrite response_sub,family_assign,!ArithmeticLocalAssignments.assign_up in F.
 eapply imp_elim;[eapply imp_elim;[exact F|exact R]|exact N].
Defined.
End ArithmeticFusedZeroFrameActions.
Print Assumptions ArithmeticFusedZeroFrameActions.use.
