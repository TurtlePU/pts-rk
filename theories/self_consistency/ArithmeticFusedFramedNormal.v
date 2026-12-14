(** The physical offset observer covers the frozen worker chosen at the
    start of the captured-body induction. This remains true under binders. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticModelCarrier
 ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedModelSyntax
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetCarrier ArithmeticOffsetSubstitutionSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedCapturedNumerics
 ArithmeticFusedReentryCarrier ArithmeticFusedFutureObserverChoice ArithmeticFusedZeroSelection ArithmeticFusedZeroFrameSyntax
 ArithmeticFusedZeroPrefixReady ArithmeticFusedCapturedPrefix ArithmeticFusedFutureGuardedWorld ArithmeticFusedGradedFunding
 ArithmeticOffsetShiftEnvelopes ArithmeticTermTowerBounds.
Module ArithmeticFusedFramedNormal.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module C:=ArithmeticFusedReentryCarrier.ArithmeticFusedReentryCarrier.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation x0:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation observer x R T Wt It:=(ArithmeticTypedModelSyntax.instance (C.terminal x) R T Wt It).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation cert:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation low q n t:=(ArithmeticNormalizedFacts.fact (Q.src_aux q) (Succ (Q.src_bound q)) ArithmeticNormalizedProgram.Normal [n;t]).
Definition bounds G s R T Wt It (H:=observer (x0 s) R T Wt It) (q:=E.target s):
 derives G (And (Le (syntax_bound H) (Q.src_bound q)) (Le (normal_bound H) (Q.src_bound q))).
Proof.
 apply and_intro;eapply transitive with (t:=C.target (x0 s));[unfold C.target;ArithmeticFusedZeroSelection.pick|
 apply ArithmeticFusedFutureObserverChoice.reentry_input|unfold C.target;ArithmeticFusedZeroSelection.pick|apply ArithmeticFusedFutureObserverChoice.reentry_input].
Defined.
Definition relative_normal G H q n u (room:derives G (And (Le (syntax_bound H) (Q.src_bound q)) (Le (normal_bound H) (Q.src_bound q))))
 (mh:derives G (conditions H)) (mq:derives G (cert q)) (nh:derives G (norm H n u)):derives G (low q n u).
Proof.
 eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound H) (Q.src_bound q) (syntax_bound H) (Q.src_bound q));
 [exact (and_right _ _ _ room)|exact (and_left _ _ _ room)|exact (original_model _ _ mh)|
 exact (ArithmeticTypingOffsetSetup.source_original _ _ mq)|exact (normal_model _ _ mh)|
 exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ mq)|exact nh].
Defined.
Definition relative_scope G H q n u (room:derives G (And (Le (syntax_bound H) (Q.src_bound q)) (Le (normal_bound H) (Q.src_bound q))))
 (mh:derives G (conditions H)) (mq:derives G (cert q)) (nh:derives G (norm H n u)):
 derives G (ArithmeticTypingOffsetOrigin.type_scope q n u).
Proof.
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions _ _ mq) as sub.
 eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticTypingOffsetModels.scope_input_bound,mq|
 apply ArithmeticTypingOffsetModels.scope_original,mq|exact (ArithmeticOffsetSubstitutionSetup.source_model _ _ sub)|].
 apply ArithmeticTypingOffsetCarrier.normal_subject;[exact mq|exact (relative_normal G H q n u room mh mq nh)].
Defined.
Definition normal G s R T Wt It n u:=relative_normal G _ _ n u (bounds G s R T Wt It).
Definition scope G s R T Wt It n u:=relative_scope G _ _ n u (bounds G s R T Wt It).
End ArithmeticFusedFramedNormal.
Print Assumptions ArithmeticFusedFramedNormal.scope.
