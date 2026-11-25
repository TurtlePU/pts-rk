(** Starting data and the application premises extracted from the literal bounded binary trace. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticCheckerRules ArithmeticTreeDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticTypedSourceBinaryBudget ArithmeticTypedSourceApplicationOrigin ArithmeticOriginalStepProgram ArithmeticNormalStepExclusion ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornSyntax ArithmeticBetaPrefix ArithmeticNormalizedProgram.
Module ArithmeticTypedSourceBinaryProfiles.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticTypedSourceTreeViews.ArithmeticTypedSourceTreeViews ArithmeticCheckerRules.ArithmeticCheckerRules.
Import ArithmeticTypedSourceApplicationRules.ArithmeticTypedSourceApplicationRules.
Definition leaf (variable:bool):=if variable then TVar else TSort.
Definition leaf_beta G V R m Q n variable i y : ArithmeticRelativeHornCases.branch ArithmeticOriginalStepProgram.beta_rule G V R m Q (Succ V)
 (ArithmeticOriginalStepProgram.query n (unary (leaf variable) i) y) Bot.
Proof.
 unfold ArithmeticRelativeHornCases.branch;rewrite ArithmeticOriginalStepProgram.beta_size.
 match goal with |-derives ?C _=>pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticOriginalStepProgram.beta_rule R m Q (Succ V) Context
 [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);Var 4] [n;unary (leaf variable) i;y] 1 eq_refl (here _ _)) as E end.
 rewrite ArithmeticOriginalStepProgram.beta_size in E;cbn [nth] in E;unfold up in E;rewrite ArithmeticArgumentPruning.unary_rename in E.
 eapply (ArithmeticTreeDeductions.unary_distinct _ TApp (leaf variable));[destruct variable;discriminate|exact E].
Defined.
Definition leaf_context G q side V R m Q n variable i y : ArithmeticRelativeHornCases.branch (ArithmeticTerminalWorkerProfile.original_rule q side) G V R m Q (Succ V)
 (ArithmeticOriginalStepProgram.query n (unary (leaf variable) i) y) Bot.
Proof.
 unfold ArithmeticRelativeHornCases.branch;rewrite ArithmeticTerminalWorkerProfile.rule_size.
 match goal with |-derives ?C _=>pose proof (ArithmeticRelativeHornArguments.argument C (ArithmeticTerminalWorkerProfile.original_rule q side) R m Q (Succ V) Context
 (ArithmeticNormalStepExclusion.node_arguments q side) [n;unary (leaf variable) i;y] 1 (ArithmeticTerminalWorkerProfile.rule_head q side) (here _ _)) as E end.
 rewrite ArithmeticTerminalWorkerProfile.rule_size in E;cbn [ArithmeticNormalStepExclusion.node_arguments nth] in E;unfold up in E;rewrite ArithmeticArgumentPruning.unary_rename in E.
 eapply (ArithmeticTreeDeductions.unary_distinct _ (ArithmeticBinaryConstructors.tag q) (leaf variable));[destruct q,variable;discriminate|exact E].
Defined.
Definition leaf_exclude G V R m Q n variable i y (MQ:derives G (ArithmeticOriginalStepProgram.model V R m Q))
 (S:derives G (ArithmeticOriginalStepProgram.fact V Q n (unary (leaf variable) i) y)) : derives G Bot.
Proof.
 eapply ArithmeticOriginalStepProgram.cases;[|exact MQ|exact S]. split;[apply leaf_beta|].
 split;[apply (leaf_context _ ArithmeticBinaryConstructors.PiNode true)|].
 split;[apply (leaf_context _ ArithmeticBinaryConstructors.PiNode false)|].
 split;[apply (leaf_context _ ArithmeticBinaryConstructors.LamNode true)|].
 split;[apply (leaf_context _ ArithmeticBinaryConstructors.LamNode false)|].
 split;[apply (leaf_context _ ArithmeticBinaryConstructors.AppNode true)|].
 split;[apply (leaf_context _ ArithmeticBinaryConstructors.AppNode false)|exact tt].
Defined.
Theorem leaf_profile G V R m Q n variable i (MQ:derives G (ArithmeticOriginalStepProgram.model V R m Q))
 (BV:derives G (Le (Succ Zero) V)) (BI:derives G (Le (unary (leaf variable) i) V)) :
 derives G (ArithmeticPartialWorkerProfile.profile V Q n (unary (leaf variable) i) Zero (unary (leaf variable) i)).
Proof.
 eapply ArithmeticTerminalWorkerProfile.terminal_profile;[|exact BV|exact BI].
 pose proof (renaming _ _ S MQ) as PQ;rewrite ArithmeticOriginalStepProgram.model_rename in PQ.
 apply all_intro,imp_intro,imp_intro;unfold shift_term;rewrite ArithmeticArgumentPruning.unary_rename.
 eapply leaf_exclude;[do 2 apply under;exact PQ|apply here].
Qed.
Definition bottom_profile V Q:=ArithmeticPartialWorkerProfile.profile V Q Zero bottom_type Zero bottom_type.
Definition bottom_initialized G V R m Q c t
 (MQ:derives G (ArithmeticOriginalStepProgram.model V R m Q)) (H:derives G (fact R (Succ V) Tree [c;bottom_claim t])) :
 derives G (bottom_profile V Q).
Proof.
 assert (BT:derives G (Le bottom_type V)).
 { eapply transitive;[|exact (ArithmeticTypedSourceApplicationOrigin.field_bound _ _ _ _ _ 1 H)].
   unfold bottom_claim,tj,unary;do 3 (eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
   apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. }
 assert (BV:derives G (Le (Succ Zero) V)).
 { eapply transitive;[|exact BT]. eapply transitive;[apply successor_monotone,zero|apply ArithmeticBinaryConstructors.first_bound]. }
 unfold bottom_profile;eapply ArithmeticProfileConstruction.replace_height;[apply arithmetic,addition_zero|].
 eapply (ArithmeticProfileConstruction.product_profile G V Q R m Zero _ _ Zero Zero);[exact MQ| | | |exact BT].
 - eapply (leaf_profile _ _ _ _ _ _ false);[exact MQ|exact BV|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact BT]].
 - eapply (leaf_profile _ _ _ _ _ _ true);[exact MQ|exact BV|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact BT]].
 - eapply left_equality;[apply successor,symmetry;apply arithmetic,addition_zero|exact BV].
Defined.

Definition when_app V R c t:=ArithmeticBoundedQuantifierBlocks.alls 2 V
 (Imp (Eq (up 2 t) (binary TApp (Var 1) (Var 0)))
  (ArithmeticTypedSourceApplicationOrigin.origin (ArithmeticTypedSourceApplicationOrigin.fields (up 2 V) (up 2 R) (nc 0) (atom GEmpty) (Var 1) (Var 0) (up 2 c)))).
Lemma origin_fields V R z D f u c rho : rename_formula rho (ArithmeticTypedSourceApplicationOrigin.origin (ArithmeticTypedSourceApplicationOrigin.fields V R z D f u c))=
 ArithmeticTypedSourceApplicationOrigin.origin (ArithmeticTypedSourceApplicationOrigin.fields (rename_term rho V) (rename_term rho R) (rename_term rho z) (rename_term rho D) (rename_term rho f) (rename_term rho u) (rename_term rho c)).
Proof. rewrite ArithmeticTypedSourceApplicationOrigin.origin_rename;reflexivity. Qed.
Lemma origin_fields_subst V R z D f u c rho : subst_formula rho (ArithmeticTypedSourceApplicationOrigin.origin (ArithmeticTypedSourceApplicationOrigin.fields V R z D f u c))=
 ArithmeticTypedSourceApplicationOrigin.origin (ArithmeticTypedSourceApplicationOrigin.fields (subst_term rho V) (subst_term rho R) (subst_term rho z) (subst_term rho D) (subst_term rho f) (subst_term rho u) (subst_term rho c)).
Proof. rewrite ArithmeticTypedSourceApplicationOrigin.origin_subst;reflexivity. Qed.
Lemma when_app_rename V R c t f : rename_formula f (when_app V R c t)=when_app (rename_term f V) (rename_term f R) (rename_term f c) (rename_term f t).
Proof. unfold when_app;rewrite all_block_rename;cbn [rename_formula];rewrite origin_fields,ArithmeticBinaryConstructors.binary_rename,!up_rename;reflexivity. Qed.
Lemma when_app_subst V R c t f : subst_formula f (when_app V R c t)=when_app (subst_term f V) (subst_term f R) (subst_term f c) (subst_term f t).
Proof. unfold when_app;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];rewrite origin_fields_subst,!lifted_up;reflexivity. Qed.
Definition source_app G V R c t (MR:derives G (model V R (Succ V))) (HT:derives G (fact R (Succ V) Tree [c;bottom_claim t])) :
 derives G (when_app V R c t).
Proof.
 pose proof (push 2 V G _ MR) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 V G _ HT) as PH;unfold raise in PH;rewrite fact_rename in PH;cbn [map rename_term] in PH;rewrite claim_rename in PH.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply ArithmeticTypedSourceApplicationOrigin.application;[apply under;exact PM|].
 eapply two_equal;[apply eq_reflexivity|apply tj_equal;[apply eq_reflexivity|apply eq_reflexivity|apply here|apply eq_reflexivity]|apply under;exact PH].
Defined.
Definition details V R Q p c t d:=And (root_point V R p c t d)
 (And (ArithmeticTypedSourceBinaryBudget.budget d c) (And (bottom_profile V Q) (when_app V R c t))).
Definition payload V R Q p:=ArithmeticBoundedQuantifierBlocks.exists_block 3 V
 (details (up 3 V) (up 3 R) (up 3 Q) (up 3 p) (Var 2) (Var 1) (Var 0)).
Lemma details_rename V R Q p c t d f : rename_formula f (details V R Q p c t d)=
 details (rename_term f V) (rename_term f R) (rename_term f Q) (rename_term f p) (rename_term f c) (rename_term f t) (rename_term f d).
Proof. unfold details,bottom_profile;cbn [rename_formula];rewrite root_point_rename,ArithmeticTypedSourceBinaryBudget.budget_rename,ArithmeticPartialWorkerProfile.profile_rename,when_app_rename;reflexivity. Qed.
Lemma details_subst V R Q p c t d f : subst_formula f (details V R Q p c t d)=
 details (subst_term f V) (subst_term f R) (subst_term f Q) (subst_term f p) (subst_term f c) (subst_term f t) (subst_term f d).
Proof. unfold details,bottom_profile;cbn [subst_formula];rewrite root_point_subst,ArithmeticTypedSourceBinaryBudget.budget_subst,ArithmeticPartialWorkerProfile.profile_subst,when_app_subst;reflexivity. Qed.
Lemma payload_rename V R Q p f : rename_formula f (payload V R Q p)=
 payload (rename_term f V) (rename_term f R) (rename_term f Q) (rename_term f p).
Proof. unfold payload;rewrite block_rename,details_rename,!up_rename;reflexivity. Qed.
Lemma payload_subst V R Q p f : subst_formula f (payload V R Q p)=
 payload (subst_term f V) (subst_term f R) (subst_term f Q) (subst_term f p).
Proof. unfold payload;rewrite ArithmeticGroundHornSyntax.block_subst,details_subst,!lifted_up;reflexivity. Qed.
Definition actual G V R Q p (MR:derives G (model V R (Succ V))) (MQ:derives G (ArithmeticOriginalStepProgram.model V R (Succ V) Q))
 (HR:derives G (root V R p)) : derives G (payload V R Q p).
Proof.
 pose proof (push 3 V G _ MR) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 3 V G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticOriginalStepProgram.model_rename in PQ.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR];unfold raise;rewrite payload_rename.
 eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>Var i)).
 - intros i HI;apply under;apply ArithmeticClauseAssignments.variable_bound;exact HI.
 - rewrite details_subst,!assign_up;apply and_intro;[apply here|]. apply and_intro.
   + eapply ArithmeticTypedSourceBinaryBudget.bound;[apply under;exact PM|eapply and_left;apply here].
   + apply and_intro;[eapply bottom_initialized;[apply under;exact PQ|eapply and_right;apply here]|
       eapply source_app;[apply under;exact PM|eapply and_right;apply here]].
Defined.
Definition with_step V R p:=BEx (ArithmeticFiniteSetActions.capacity (Succ V))
 (And (ArithmeticOriginalStepProgram.model (shift_term V) (shift_term R) (Succ (shift_term V)) (Var 0))
  (payload (shift_term V) (shift_term R) (Var 0) (shift_term p))).
Lemma with_step_rename V R p f : rename_formula f (with_step V R p)=with_step (rename_term f V) (rename_term f R) (rename_term f p).
Proof. unfold with_step,BEx;cbn [rename_formula];rewrite ArithmeticOriginalStepProgram.model_rename,payload_rename;cbn [rename_term];rewrite !rename_shift;reflexivity. Qed.
Lemma with_step_subst V R p f : subst_formula f (with_step V R p)=with_step (subst_term f V) (subst_term f R) (subst_term f p).
Proof. unfold with_step,BEx;cbn [subst_formula];rewrite ArithmeticOriginalStepProgram.model_subst,payload_subst;cbn [subst_term];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Definition step_exists G V R p (MR:derives G (model V R (Succ V))) (HR:derives G (root V R p)) :
 derives G (with_step V R p).
Proof.
 pose proof (renaming _ _ S MR) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ S HR) as PH;rewrite root_rename in PH.
 eapply ex_elim;[apply (ArithmeticOriginalStepProgram.exists_model G V R (Succ V))|].
 unfold shift_formula;rewrite with_step_rename;unfold with_step;apply (ex_intro _ _ (Var 0));unfold inst;cbn [subst_formula].
 rewrite ArithmeticOriginalStepProgram.model_subst,payload_subst,!instantiate_shift_term;cbn [subst_term replace_zero];rewrite ?instantiate_shift_term.
 apply and_intro;[eapply and_left;apply here|apply and_intro;[eapply and_right;apply here|]].
 eapply actual;[apply under;exact PM|eapply and_right;apply here|apply under;exact PH].
Defined.
Definition initialized V p:=BEx (ArithmeticFiniteSetActions.capacity (Succ V))
 (And (model (shift_term V) (Var 0) (Succ (shift_term V))) (with_step (shift_term V) (Var 0) (shift_term p))).
Lemma initialized_rename V p f : rename_formula f (initialized V p)=initialized (rename_term f V) (rename_term f p).
Proof. unfold initialized,BEx;cbn [rename_formula];rewrite model_rename,with_step_rename;cbn [rename_term];rewrite !rename_shift;reflexivity. Qed.
Theorem initialize G (HA:derives G (embed ArithmeticCheckerArithmetization.A)) : derives G (initialized (Var 0) (Var 1)).
Proof.
 eapply ex_elim;[exact (binary_root G HA)|]. unfold shift_formula;rewrite initialized_rename;unfold initialized.
 apply (ex_intro _ _ (Var 0));unfold inst;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,
 with_step_subst,!instantiate_shift_term;cbn [subst_term replace_zero];rewrite ?instantiate_shift_term.
 apply and_intro;[eapply and_left;apply here|apply and_intro;[eapply and_left;eapply and_right;apply here|]].
 eapply step_exists;[eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Qed.
Definition sentence:=All (All (Imp (embed ArithmeticCheckerArithmetization.A) (initialized (Var 0) (Var 1)))).
Theorem universal : derives [] sentence.
Proof. do 2 apply all_intro;apply imp_intro,initialize,here. Qed.
End ArithmeticTypedSourceBinaryProfiles.
Print Assumptions ArithmeticTypedSourceBinaryProfiles.leaf_profile.
Print Assumptions ArithmeticTypedSourceBinaryProfiles.bottom_initialized.
Print Assumptions ArithmeticTypedSourceBinaryProfiles.initialize.
Print Assumptions ArithmeticTypedSourceBinaryProfiles.universal.
