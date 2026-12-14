(** The original source typing bounds both computed outputs of every indexed
    application point at the caller's existing result allowance. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedCapturedNumerics ArithmeticFusedFutureLiftedReplay ArithmeticFusedFutureRankOneResult
 ArithmeticFusedPhysicalPrices ArithmeticFusedFutureTypingDepth ArithmeticFusedFutureSourceNormality
 ArithmeticFusedEnvironmentWidth ArithmeticFusedIndexedMemoryResult ArithmeticFusedFutureGuardedFrame.
Module ArithmeticFusedOuterNeutralResult.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Definition pack G O s v w z seed g t A u V (ready:ArithmeticFusedFutureFamilyContext.ready G s v w z)
 (input:derives G (typing (origin s) (arity v) (domain v) t A))
 (point:derives G (ArithmeticFusedIndexedMemoryResult.point O (source s) (tick v) (local s v) (worlds s v) seed g t A u V)):
 derives G (ArithmeticFusedIndexedMemoryResult.result O (source s) (tick v) (local s v) (worlds s v)
 (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed g t A).
Proof.
 pose (st:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Started).
 pose (mo:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.OriginModel).
 pose (pr:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Profile).
 pose (mk:=ArithmeticFusedCapturedNumerics.worker_conditions G s v st).
 assert (calls:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s) (bound s)
  (arity v) (domain v) (depth v) (env v))) by (field st).
 pose (ty:=ArithmeticFusedFutureTypingDepth.original_fact G s v _ _ st (ArithmeticFusedFutureSourceNormality.original G s v _ _ mo st input)).
 pose (scopes:=ArithmeticFusedPhysicalPrices.source_scopes G s v w z ready t A ty).
 pose (bound0:=ArithmeticFusedPhysicalPrices.source_bound G s v w z ready t A).
 pose (joined:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ point))).
 eapply ArithmeticFusedIndexedMemoryResult.introduce;[| |exact point].
 - apply (ArithmeticFusedFutureRankOneResult.output G (K s) (bound s) (arity v) (depth v) (env v) t u);
   [exact mk|exact (and_left _ _ _ scopes)|field pr|field pr|field calls|field calls|exact (bound0 2 ty)|
    exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ joined)))].
 - apply (ArithmeticFusedFutureRankOneResult.output G (K s) (bound s) (arity v) (depth v) (env v) A V);
   [exact mk|exact (and_right _ _ _ scopes)|field pr|field pr|field calls|field calls|exact (bound0 3 ty)|
    exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ joined))))].
Defined.
End ArithmeticFusedOuterNeutralResult.
Print Assumptions ArithmeticFusedOuterNeutralResult.pack.
