(** Read phase-independent numerical bounds directly from a legal source
    frame. In particular a genuine typing premise under a binder, together
    with the base scope equality, pays the next depth increment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticHereditaryNormalSyntax
 ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedEnvironmentFrame ArithmeticSupportedEnvironmentInterpretation ArithmeticBinderPrefixes
 ArithmeticJointFrameSyntax ArithmeticJointWorkerState ArithmeticJointWorkerReserve ArithmeticSupportedLiftReserve ArithmeticFixedOriginInterpretation
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticSupportedLiftNumerics ArithmeticFusedTerminalEnvironment
 ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroApplicationRoom ArithmeticStructuralCallBounds.
Module ArithmeticFusedZeroFrameBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Definition data F:=ArithmeticJointWorkerReserve.data_limit (logarithm F) (depth F).
Definition helpers F:=ArithmeticJointWorkerReserve.helper_limit (base F) (logarithm F) (depth F) (depth F).
Section Dynamic.
Variables (G:list formula) (F:family) (v:nat->term) (k C:term).
Hypothesis HS:derives G (state F v k C).
Definition numerical:derives G (ArithmeticJointWorkerState.state (worker v) (base F) (logarithm F) (depth F) (v 8) (v 9) (v 10)).
Proof. eapply and_left;eapply and_left;exact HS. Defined.
Definition profile:derives G (ArithmeticFusedZeroBinderBudget.profile (entry_size F) (v 8) (v 12) k (v 14)).
Proof. eapply and_left;do 4 eapply and_right;exact HS. Defined.
Definition environment:derives G (ArithmeticSupportedEnvironmentSyntax.environment (origin F) (source_prefix F) (target_prefix F) (worker v)
 (v 11) Zero (source_scope F) (source_context F) (target_scope F) (target_context F) (v 8) k C (v 12) (v 13) (v 14)).
Proof. eapply and_left;do 2 eapply and_right;exact HS. Defined.
Definition local_conditions:derives G (conditions (worker v)).
Proof. eapply and_left;eapply and_right;exact HS. Defined.
Definition prefixes:derives G (ArithmeticBinderPrefixes.state (source_prefix F) (target_prefix F)
 (source_scope F) (source_context F) (target_scope F) (target_context F) (v 8) k C (v 12) (v 13)).
Proof. do 4 eapply and_right;eapply and_left;exact HS. Defined.
Definition within:derives G (Le (v 8) (depth F)).
Proof. eapply and_left;eapply and_right;exact numerical. Defined.
Definition next_depth C' t A (T:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin F) (Succ k) C' t A))
 (H:derives G (Le (normal_bound (origin F)) (depth F))):derives G (Le (Succ (v 8)) (depth F)).
Proof.
 eapply transitive;[|exact H];eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone|].
 - eapply right_equality;[apply symmetry;eapply and_left;exact prefixes|apply ArithmeticDigitBounds.extend_left].
 - apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ k;C';t;A] 0 T).
Defined.
Definition scope_data:derives G (ArithmeticFusedZeroApplicationRoom.context (raw F) (v 12) k (v 14)).
Proof.
 pose proof (ArithmeticFusedZeroBinderBudget.fields _ _ _ _ _ _ _ _ profile within (ArithmeticOrderDeductions.reflexive G (entry_size F))) as H.
 apply and_intro;[eapply and_left;exact H|apply and_intro;[eapply and_left;eapply and_right;exact H|eapply and_left;do 2 eapply and_right;exact H]].
Defined.
Definition local_worker:derives G (Le (worker_bound (worker v)) (data F)).
Proof. apply (ArithmeticJointWorkerReserve.field_limit G (logarithm F) (v 8) (depth F) (v 9));[exact within|
 exact (ArithmeticJointWorkerState.logarithm _ _ _ _ _ _ _ _ numerical)|exact (ArithmeticJointWorkerState.worker _ _ _ _ _ _ _ _ numerical)]. Defined.
Definition local_context:derives G (Le (v 10) (data F)).
Proof. apply (ArithmeticJointWorkerReserve.field_limit G (logarithm F) (v 8) (depth F) (v 9));[exact within|
 exact (ArithmeticJointWorkerState.logarithm _ _ _ _ _ _ _ _ numerical)|exact (ArithmeticJointWorkerState.context _ _ _ _ _ _ _ _ numerical)]. Defined.
Definition source_context_bound:derives G (Le C (data F)).
Proof. eapply transitive;[eapply and_left;do 2 eapply and_right;eapply and_left;exact HS|exact local_context]. Defined.
Definition target_context_bound:derives G (Le (v 13) (data F)).
Proof. eapply transitive;[eapply and_left;do 3 eapply and_right;eapply and_left;exact HS|exact local_context]. Defined.
Definition target_scope_bound:derives G (Le (v 12) (data F)).
Proof. eapply transitive;[|exact local_worker];apply ArithmeticDiscreteOrder.reflects.
 exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [v 12;k;v 14] 0 (and_left _ _ _ environment)).
Defined.
Definition entry_bound_data:derives G (Le (v 11) (data F)).
Proof. eapply and_left;do 5 eapply and_right;exact HS. Defined.
Definition covers (S:derives G (Le (helpers F) (syntax_bound (terminal F))))
 (W:derives G (Le (data F) (worker_bound (terminal F)))) (N:derives G (Le (helpers F) (normal_bound (terminal F))))
 (E:derives G (Le (helpers F) (entry_bound (terminal F)))):derives G (ArithmeticFusedTerminalEnvironment.covers (worker v) (terminal F)).
Proof.
 pose proof (ArithmeticJointWorkerState.helpers _ _ _ _ _ _ _ _ numerical) as H.
 pose proof (ArithmeticSupportedLiftReserve.helper_monotone G (base F) (logarithm F) (depth F) (v 8) (depth F) within) as HH.
 apply and_intro;[eapply transitive;[eapply and_left;exact H|eapply transitive;[exact HH|exact S]]|].
 apply and_intro;[eapply transitive;[exact local_worker|exact W]|].
 apply and_intro;eapply transitive;[eapply and_left;eapply and_right;exact H|eapply transitive;[exact HH|exact N]|
 do 2 eapply and_right;exact H|eapply transitive;[exact HH|exact E]].
Defined.
Definition terminal_environment (MT:derives G (conditions (terminal F)))
 (cover:derives G (ArithmeticFusedTerminalEnvironment.covers (worker v) (terminal F))):
 derives G (And (ArithmeticTypedEnvironmentSyntax.scoped (terminal F) (v 12) k (v 14))
 (ArithmeticHereditaryNormalSyntax.environment (terminal F) (v 12) (v 14))).
Proof.
 apply and_intro.
 - eapply (ArithmeticTypedDestinationCarriers.worker G (worker v) (terminal F) ArithmeticHereditaryProgram.EnvScope [v 12;k;v 14]);
 [exact local_conditions|exact MT|eapply and_left;exact cover|eapply and_left;eapply and_right;exact cover|eapply and_left;exact environment].
 - eapply (ArithmeticTypedDestinationCarriers.normal_environment G (worker v) (terminal F));[exact local_conditions|exact MT|
 eapply and_left;exact cover|eapply and_left;do 2 eapply and_right;exact cover|do 3 eapply and_right;exact cover|eapply and_left;eapply and_right;exact environment].
Defined.
Definition interpreted
 (MS:derives G (conditions (classes F))) (MQ:derives G (conditions (destination F)))
 (PO:derives G (ArithmeticTypingOffsetSetup.conditions (source_prefix F))) (QO:derives G (ArithmeticTypingOffsetSetup.conditions (target_prefix F)))
 (PS:derives G (Le (ArithmeticTypingOffsetParameters.out_bound (source_prefix F)) (syntax_bound (classes F))))
 (PN:derives G (Le (ArithmeticTypingOffsetParameters.out_aux_bound (source_prefix F)) (normal_bound (classes F))))
 (QS:derives G (Le (ArithmeticTypingOffsetParameters.out_bound (target_prefix F)) (syntax_bound (destination F))))
 (QN:derives G (Le (ArithmeticTypingOffsetParameters.out_aux_bound (target_prefix F)) (normal_bound (destination F))))
 (DP:derives G (Le (depth F) (ArithmeticTypingOffsetParameters.amount (source_prefix F))))
 (DQ:derives G (Le (depth F) (ArithmeticTypingOffsetParameters.amount (target_prefix F))))
 (SP:derives G (Le (data F) (ArithmeticFixedOriginInterpretation.seed (source_prefix F))))
 (SQ:derives G (Le (data F) (ArithmeticFixedOriginInterpretation.seed (target_prefix F))))
 (TT:derives G (Le (ArithmeticSupportedEnvironmentFrame.typing_limit (data F) (data F) (data F))
 (ArithmeticTypingOffsetParameters.out_aux_bound (target_prefix F)))) :
 derives G (ArithmeticSupportedEnvironmentFrame.frame (classes F) (source_prefix F) (target_prefix F) (destination F) (v 11)
 (source_scope F) (source_context F) (target_scope F) (target_context F) (v 8) k C (v 12) (v 13)).
Proof.
 do 8 (apply and_intro;[assumption|]).
 apply and_intro;[eapply transitive;[exact within|exact DP]|].
 apply and_intro;[eapply transitive;[exact within|exact DQ]|].
 apply and_intro;[eapply and_left;exact prefixes|apply and_intro;[eapply and_left;eapply and_right;exact prefixes|]].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact prefixes|apply and_intro;[do 3 eapply and_right;exact prefixes|]].
 apply and_intro;[eapply transitive;[exact source_context_bound|exact SP]|].
 apply and_intro;[eapply transitive;[exact target_context_bound|exact SQ]|].
 eapply transitive;[|exact TT];apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact target_scope_bound|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact target_context_bound|].
 do 2 (apply ArithmeticStructuralCallBounds.pair_monotone;[exact entry_bound_data|]);apply reflexive.
Defined.
End Dynamic.
End ArithmeticFusedZeroFrameBounds.
Print Assumptions ArithmeticFusedZeroFrameBounds.next_depth.
Print Assumptions ArithmeticFusedZeroFrameBounds.interpreted.
