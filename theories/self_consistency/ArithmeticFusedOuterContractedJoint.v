(** Assemble a caller observation from two actual compact replacements and
    residual validity. Observation of the empty path supplies every ordinary
    prefix in the caller's selected window. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedReplacementSyntax ArithmeticTypedDestinationCarriers ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionCarrier ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedReturnEdge
 ArithmeticFusedFutureGuardedCompletion ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureGuardedPrefixes
 ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureInsertions ArithmeticFusedInsertionPaths ArithmeticFusedPathClosure
 ArithmeticFusedResidualObservation ArithmeticFusedIndexedSlots ArithmeticFusedOuterNeutralScope.
Module ArithmeticFusedOuterContractedJoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation low s v t x:=(replaced (K s) one (depth v) (env v) t x).
Local Abbreviation scope:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation valid:=ArithmeticFusedIndexedSlots.result.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let b:=constr:(and_right _ _ _ h) in field b].

Definition high G s v r n E t x (start0:derives G (start s v)) (raw:derives G (replaced (K s) r n E t x)):
 derives G (replaced (interpretation s) r n E t x).
Proof.
 pose (spec:=and_right _ _ _ (and_left _ _ _ start0)).
 pose (cc:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ spec))).
 eapply (ArithmeticTypedDestinationCarriers.worker G (K s) (interpretation s) ArithmeticHereditaryProgram.Replace);
 [exact (ArithmeticFusedCapturedNumerics.worker_conditions _ _ _ start0)|
  exact (ArithmeticFusedFutureGuardedCompletion.target_model _ _ _ start0)|field cc|field cc|exact raw].
Defined.

Definition join G s v w z e I g seed t A x V (next:=ArithmeticFusedFutureWindow.narrow v e I)
 (r:C.ready G s v w z) (at_next:derives G (start s next))
 (subject:derives G (low s v t x)) (classifier0:derives G (low s v A V))
 (typed:derives G (typing (interpretation s) (depth v) (context v) x V))
 (normal0:derives G (ArithmeticHereditaryNormalSyntax.normal (interpretation s) (depth v) x))
 (rank:derives G (ArithmeticTypedReplacementSyntax.head_change (classifier s) one (arity v) (domain v) t A x))
 (validity:derives G (valid (worlds s next) seed g (depth v) (context v) x V)):
 derives G (ArithmeticFusedFutureComputedEntry.joined (local s next) t A x V).
Proof.
 pose (st:=C.facts r C.Started). pose (fund:=C.facts r C.Funding).
 assert (nf:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (depth v) (env v))) by (field (C.facts r C.Profile)).
 pose (sc:=ArithmeticFusedCapturedReturnEdge.scope_output G s v st fund one (depth v) (env v)).
 pose (sx:=sc t x nf subject). pose (sv:=sc A V nf classifier0).
 apply and_intro;[|apply and_intro;[apply and_intro;[exact subject|exact sx]|apply and_intro;[apply and_intro;[exact classifier0|exact sv]|]]].
 - apply and_intro;[exact (high G s v _ _ _ _ _ st subject)|apply and_intro;[exact (high G s v _ _ _ _ _ st classifier0)|]].
   apply and_intro;[exact typed|apply and_intro;assumption].
 - apply (ArithmeticFusedFutureGuardedPrefixes.ordinary G (worlds s next) I (depth v) (context v) x V).
   + exact (ArithmeticFusedFutureGuardedCompletion.ready G s next (C.price_eq r) (C.bound_eq r) at_next).
   + apply ArithmeticFusedResidualObservation.at_zero. eapply ArithmeticFusedResidualObservation.observe;[exact validity|].
     apply ArithmeticFusedPathClosure.identity;exact (ArithmeticFusedOuterNeutralScope.node_bound_scoped _ s next _ _ at_next sx sv).
Defined.
End ArithmeticFusedOuterContractedJoint.
Print Assumptions ArithmeticFusedOuterContractedJoint.join.
