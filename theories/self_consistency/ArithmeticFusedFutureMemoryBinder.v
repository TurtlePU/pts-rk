(** The returned physical binder preserves the original-observer memory.
    All helper guards are paid by the existing joint numerical state. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureBinderReturn
 ArithmeticFusedFutureSourceMemory ArithmeticRetainedLambdaMemoryReturn ArithmeticJointWorkerState
 ArithmeticJointWorkerReserve ArithmeticSupportedLiftReserve ArithmeticJointWorkerDataGuards
 ArithmeticSupportedLiftInstances ArithmeticSupportedLiftResult ArithmeticFusedFutureFrameAnchor
 ArithmeticFusedFutureLiftedReplay ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedFutureMemoryBinder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition returned G O s v A T Y e I a
 (mo:derives G (conditions (origin s))) (h:derives G (start s v))
 (next:derives G (Le (Succ (tick v)) (duration s)))
 (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v a)))
 (replaced:derives G (ArithmeticTypedEnvironmentSyntax.replaced (physical s) (Succ Zero) (depth v) (env v) A T))
 (shifted:derives G (ArithmeticSupportedLiftResult.shifted (ArithmeticFusedFutureBinderReturn.worker s v a) (env v) Y))
 (old:derives G (ArithmeticFusedFutureSourceMemory.memory O s v)):
 derives G (ArithmeticFusedFutureSourceMemory.memory O (ArithmeticFusedFutureBinderReturn.setup s v a)
  (ArithmeticFusedFutureBinderReturn.frame s v A T Y e I)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))) as joint.
 pose proof (and_left _ _ _ joint) as state.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ joint)))) as prefix.
 assert (replay:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s)
  (ArithmeticWorkerConstructionSetup.source (worker s)) (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 pose proof (ArithmeticJointWorkerState.logarithm _ _ _ _ _ _ _ _ state) as log.
 pose proof (ArithmeticJointWorkerState.worker _ _ _ _ _ _ _ _ state) as worker_size.
 pose proof (ArithmeticJointWorkerState.context _ _ _ _ _ _ _ _ state) as context_size.
 pose proof (ArithmeticJointWorkerState.helpers _ _ _ _ _ _ _ _ state) as helpers.
 pose proof (ArithmeticFusedFutureBinderChoice.floor G (worker s) (original_ctx s) (original_target s)) as floor.
 pose proof (ArithmeticJointWorkerReserve.update_limit _ _ _ _ _ _ _ floor ltac:(field state) next log worker_size context_size) as update.
 pose proof (ArithmeticSupportedLiftReserve.completion_bound _ _ _ _ _ _ _ _ floor ltac:(field state)
  next log worker_size context_size helpers) as completion.
 eapply (ArithmeticRetainedLambdaMemoryReturn.allocated G (origin s) O (physical s) (clock v) (cost v)
  (ArithmeticFusedFutureBinderChoice.source (origin s))
  (ArithmeticFusedFutureBinderChoice.srct (tables s)) (ArithmeticFusedFutureBinderChoice.srcn (tables s))
  (ArithmeticTypingOffsetParameters.src_bound (target s))
  (ArithmeticFusedFutureBinderChoice.dstt (tables s)) (ArithmeticFusedFutureBinderChoice.dstn (tables s))
  (duration s) (ArithmeticFusedFutureBinderChoice.raw (origin s) (worker s) (original_ctx s) (original_target s) (duration s))
  (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s))
  (ArithmeticFusedFutureBinderChoice.srcm (tables s)) (ArithmeticFusedFutureBinderChoice.dstm (tables s)) a
  (storage v) (target_depth v) (original_target s) (passed v) (arity v) (domain v) (depth v) (context v)
  A T (env v) Y (Succ Zero) (target_depth v)).
 - field (and_left _ _ _ replay).
 - exact worker_size.
 - field (and_left _ _ _ h).
 - field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h)))).
 - exact fresh.
 - exact completion.
 - eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;field joint|exact next].
 - exact update.
 - eapply transitive;[field joint|eapply ArithmeticFusedFutureFrameAnchor.data_bound;exact joint].
 - field prefix.
 - exact replaced.
 - exact (original_model _ _ mo).
 - field h.
 - field h.
 - exact old.
 - exact shifted.
Defined.
End ArithmeticFusedFutureMemoryBinder.
Print Assumptions ArithmeticFusedFutureMemoryBinder.returned.
