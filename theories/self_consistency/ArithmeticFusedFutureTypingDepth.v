(** In the typing induction each physical binder consumes one source
    binder. The actual child typing pays for the next worker tick, even
    when its subject is a hidden classifier rather than a proper subterm. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticBinderPrefixes ArithmeticJointFrameSyntax
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderReturn ArithmeticFusedFutureBinderChoice
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticRelativeModelCarrier.
Module ArithmeticFusedFutureTypingDepth.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation E:=ArithmeticFusedFutureFrameEntries.start.
Local Abbreviation tick:=ArithmeticFusedFutureFrameEntries.tick.
Local Abbreviation passed:=ArithmeticFusedFutureFrameEntries.passed.
Local Abbreviation arity:=ArithmeticFusedFutureFrameEntries.arity.
Local Abbreviation domain:=ArithmeticFusedFutureFrameEntries.domain.
Local Abbreviation duration:=ArithmeticFusedFutureFrameEntries.duration.
Local Abbreviation original_bound s:=(ArithmeticFusedFutureBinderChoice.source (ArithmeticFusedFutureFrameEntries.origin s)).
Local Abbreviation original_typing s k C t A:=(ArithmeticNormalizedFacts.fact (ArithmeticFusedFutureFrameEntries.src_normal s)
 (Succ(original_bound s)) ArithmeticNormalizedProgram.Typing [k;C;t;A]).
Definition aligned v:=Eq (tick v)(passed v).
Theorem original_fact G s v op xs (H:derives G (E s v))
 (F:derives G (ArithmeticNormalizedFacts.fact (ArithmeticFusedFutureFrameEntries.src_normal s)(Succ(original_bound s)) op xs)):
 derives G (ArithmeticNormalizedFacts.fact (normal_table(ArithmeticFusedFutureFrameEntries.classifier s))
 (Succ(normal_bound(ArithmeticFusedFutureFrameEntries.classifier s))) op xs).
Proof.
 pose (P:=ArithmeticFusedFutureFrameEntries.independent s).
 pose proof (and_left _ _ _ (and_right _ _ _ H)) as M.
 pose proof (ArithmeticTypingOffsetModels.source_target_bound G P M) as grow.
 eapply (ArithmeticRelativeModelCarrier.two_model_fact G (original_bound s)
 (ArithmeticTypingOffsetParameters.out_aux_bound P) (original_bound s) (ArithmeticTypingOffsetParameters.out_bound P)
 (ArithmeticFusedFutureFrameEntries.src_graph s) (ArithmeticTypingOffsetParameters.out_original P)
 (ArithmeticFusedFutureFrameEntries.src_normal s) (ArithmeticTypingOffsetParameters.out_aux P) op xs).
 - eapply transitive;[exact grow|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity G P M)].
 - exact grow.
 - exact (ArithmeticTypingOffsetSetup.source_original G P M).
 - exact (ArithmeticTypingOffsetModels.target_original G P M).
 - exact (ArithmeticTypingOffsetSetup.source_auxiliary G P M).
 - exact (ArithmeticTypingOffsetSetup.target_auxiliary G P M).
 - exact F.
Qed.
Theorem source_depth G s v (H:derives G (E s v)):derives G (Le (passed v)(arity v)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))) as joint.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ joint)))) as prefixes.
 eapply right_equality;[apply symmetry;eapply and_left;exact prefixes|apply ArithmeticDigitBounds.extend_left].
Qed.
Theorem next G s v A t T (H:derives G (E s v)) (Clock:derives G (aligned v))
 (Child:derives G (original_typing s (Succ(arity v))(ArithmeticCheckerProgram.binary GExtend (domain v) A) t T))
 (Bound:derives G (Le (original_bound s)(duration s))):derives G (Le (Succ(tick v))(duration s)).
Proof.
 eapply left_equality;[apply symmetry,successor;exact Clock|].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact (source_depth G s v H)|].
 eapply transitive;[|exact Bound];apply ArithmeticDiscreteOrder.reflects.
 exact (ArithmeticCheckerFacts.field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
 [Succ(arity v);ArithmeticCheckerProgram.binary GExtend (domain v) A;t;T] 0 Child).
Qed.
Theorem aligned_next G s v A U F h I (H:derives G (aligned v)):
 derives G (aligned (ArithmeticFusedFutureBinderReturn.frame s v A U F h I)).
Proof. apply successor;exact H. Qed.
End ArithmeticFusedFutureTypingDepth.
Print Assumptions ArithmeticFusedFutureTypingDepth.original_fact.
Print Assumptions ArithmeticFusedFutureTypingDepth.next.
Print Assumptions ArithmeticFusedFutureTypingDepth.aligned_next.
