(** The recovered whole-table observer does not fit the existing prefix
    horizon. This compares the literal bounds, not possible smaller source
    certificates or a differently chosen zero-rank family. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticRawNormalRecoverySyntax ArithmeticHereditaryNormalSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticFusedContextRecovery ArithmeticFusedFutureAnchor ArithmeticFusedFutureObserverChoice
 ArithmeticFusedFutureFrameEntries ArithmeticRetainedNormalOrigin ArithmeticRetainedOriginObserver.
Module ArithmeticRetainedOriginHorizon.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Definition input_horizon G O W w m B h D:
 derives G (Le h (ArithmeticFusedFutureObserverChoice.input_at O W w m B h D)).
Proof.
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
 eapply transitive;[exact (ArithmeticCallBounds.call_field G Context [Add w h;D] 0)|].
 eapply transitive;[|apply ArithmeticFusedFutureObserverChoice.context_input].
 unfold ArithmeticFusedFutureAnchor.floor,
  ArithmeticFusedContextRecovery.capacity,ArithmeticFusedFutureObserverChoice.context_head.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 apply ArithmeticAdditionCancellation.extend_right.
Defined.
Definition scope_horizon G s (H:derives G (ArithmeticTypingOffsetSetup.conditions (target s))):
 derives G (Le (duration s) (scope_bound (target s))).
Proof.
 eapply transitive;[|exact (ArithmeticTypingOffsetModels.source_scope_bound G _ H)].
 apply input_horizon.
Defined.
Definition budget_strict G P:derives G (Le (Succ (scope_bound P)) (ArithmeticRetainedNormalOrigin.budget P)).
Proof.
 eapply transitive;[|unfold ArithmeticRetainedNormalOrigin.budget;apply ArithmeticDigitBounds.extend_left].
 unfold ArithmeticRawNormalRecoverySyntax.limit.
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 unfold ArithmeticNormalizedProgram.query,invoke,tuple_term.
 eapply transitive;[apply ArithmeticPairDeductions.left_bound|].
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Defined.
Definition no_same_horizon G s Q J I
 (H:derives G (ArithmeticTypingOffsetSetup.conditions (target s)))
 (B:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound
  (ArithmeticRetainedOriginObserver.observer (target s) Q J I)) (duration s))):derives G Bot.
Proof.
 eapply imp_elim;[apply successor_impossible|].
 eapply transitive;[apply successor_monotone;exact (scope_horizon G s H)|].
 eapply transitive;[apply budget_strict|exact B].
Defined.
End ArithmeticRetainedOriginHorizon.
Print Assumptions ArithmeticRetainedOriginHorizon.scope_horizon.
Print Assumptions ArithmeticRetainedOriginHorizon.no_same_horizon.
