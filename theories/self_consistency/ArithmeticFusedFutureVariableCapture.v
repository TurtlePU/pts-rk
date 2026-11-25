(** The physical variable consumer now constructs an actual captured closure.
    The retained observer and its reserve are fixed before the horizon; the
    source-memory query supplies the original lambda and classifier offsets. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticJointFrameSyntax ArithmeticBinderPrefixes ArithmeticTypedOffsetPrefix
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureSourceMemory ArithmeticFusedFutureComputedEntry
 ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureMapChoice ArithmeticFusedFutureObserverChoice
 ArithmeticOffsetIdentityBudget ArithmeticFusedClosureCapture ArithmeticFusedCapturedMemory ArithmeticFusedCapturedNumerics
 ArithmeticFusedCapturedPrefix ArithmeticFusedFutureSourceReserve ArithmeticDigitBounds ArithmeticEquality
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticFusedFutureBinderChoice.
Module ArithmeticFusedFutureVariableCapture.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition variable G O s v a i A u V
 (size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (MO:derives G (conditions (origin s))) (MT:derives G (conditions O))
 (F:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (h:derives G (start s v)) (st:derives G (stored_for true s v))
 (mem:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (num:derives G (fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (origin s) (domain v) i A))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) (unary TVar a) A u V))
 (head:derives G (lambda u)):
 derives G (ArithmeticFusedClosureCapture.result O (source s) (target s) (worker s) (bound s)
 (target_depth v) (original_target s) (passed v) (context v) u V).
Proof.
 pose proof (ArithmeticFusedFutureSourceMemory.complete_variable _ O s v a i A u V MO h st mem num bi lk out head) as old.
 pose proof (and_right _ _ _ (and_left _ _ _ h)) as CH.
 change (derives G (ArithmeticFusedFutureObserverChoice.chosen (origin s) (worker s) (target s) (interpretation s)
  (width s) (bound s) (price s) (duration s))) in CH.
 rewrite size in CH|-*.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))) as joint.
 eapply (ArithmeticFusedClosureCapture.funded _ O (origin s) (worker s) (maps s) (target s)
 (interpretation s) (source s) (width s) (price s) (duration s)
 (target_depth v) (original_target s) (passed v) (context v) u V);
 [exact MT|exact F|exact CH|exact reserve| |field joint|exact old].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field h].
Defined.
Definition remember G O s v a i A u V
 (size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (MO:derives G (conditions (origin s))) (MT:derives G (conditions O))
 (F:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (h:derives G (start s v)) (st:derives G (stored_for true s v))
 (mem:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (num:derives G (fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (origin s) (domain v) i A))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) (unary TVar a) A u V))
 (head:derives G (lambda u)):
 derives G (ArithmeticFusedCapturedMemory.origin O (ArithmeticWorkerConstructionSetup.source (worker s)) (source s)
 (ArithmeticFusedCapturedPrefix.target s v) (bound s) (tick v) (depth v) (context v) u V).
Proof.
 pose proof (variable G O s v a i A u V size MO MT F reserve h st mem num bi lk out head) as CAP.
 assert (HA:derives G (Le (remaining v) (ArithmeticTypingOffsetParameters.amount (target s)))).
 { change (derives G (Le (remaining v) (duration s))).
   eapply transitive;[apply ArithmeticDigitBounds.extend_left|field h]. }
 assert (NB:derives G (Le (normal_bound O) (bound s))).
 { rewrite size;eapply transitive;[apply ArithmeticFusedFutureSourceReserve.normal|].
   eapply transitive;[apply ArithmeticOffsetIdentityBudget.seed_price|].
   eapply transitive;[exact reserve|apply ArithmeticOffsetIdentityBudget.width_visible]. }
 pose proof (ArithmeticFusedCapturedMemory.origin_from_capture G O (source s) (target s) (worker s) (bound s) (tick v)
 (target_depth v) (original_target s) (passed v) (context v) u V (remaining v) (insertion v)
 (ArithmeticFusedCapturedNumerics.worker_conditions G s v h) HA NB CAP) as H0.
 eapply (ArithmeticFusedCapturedMemory.origin_depth G O (ArithmeticWorkerConstructionSetup.source (worker s)) (source s)
 (ArithmeticFusedCapturedPrefix.target s v) (bound s) (tick v) (Add (target_depth v) (passed v)) (depth v) (context v) u V);[|exact H0].
 apply ArithmeticEquality.symmetry.
 assert (J:derives G (ArithmeticJointFrameSyntax.frame (source s) (target s) (physical s)
 (ArithmeticFusedFutureBinderChoice.base (origin s) (worker s))
 (ArithmeticFusedFutureBinderChoice.logarithm (worker s) (original_ctx s) (original_target s)) (duration s)
 (tick v) (clock v) (cost v) (source_depth v) (original_ctx s) (target_depth v) (original_target s) (passed v)
 (arity v) (domain v) (depth v) (context v))) by (field h).
 field J.
Defined.
End ArithmeticFusedFutureVariableCapture.
Print Assumptions ArithmeticFusedFutureVariableCapture.variable.
Print Assumptions ArithmeticFusedFutureVariableCapture.remember.
