(** The existing physical start has a uniform upper bound on its target
    context code. The numerical component of a guarded insertion accepts
    its own seed, which is strictly larger even with the same tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticPairDeductions ArithmeticCheckerProgram
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFrameAnchor ArithmeticFusedFutureBinderChoice
 ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureAnchor ArithmeticFusedContextRecovery
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticFusedFutureWindow
 ArithmeticFusedFutureInsertionEnvelope ArithmeticFixedOriginInterpretation.
Module ArithmeticFusedCapturedReturnFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation data s:=(ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s)).
Local Abbreviation seed s:=(ArithmeticFixedOriginInterpretation.seed (target s)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].
Definition physical G s v (started:derives G (start s v)):derives G (Le (context v) (data s)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ started)))) as joint.
 eapply transitive with (t:=cost v);[field joint|eapply ArithmeticFusedFutureFrameAnchor.data_bound;exact joint].
Defined.
Definition wider G s v (started:derives G (start s v)):derives G (Le (Succ (data s)) (seed s)).
Proof.
 assert (hs:derives G (Le (Succ (data s)) (ArithmeticTypingOffsetParameters.src_bound (target s)))).
 { eapply transitive with (t:=ArithmeticFusedFutureObserverChoice.context_head (width s) (duration s) (data s)).
   - unfold ArithmeticFusedFutureObserverChoice.context_head,ArithmeticCheckerProgram.invoke.
     eapply transitive;[apply successor_monotone;exact (ArithmeticCallBounds.field 1 [Add (width s) (duration s);data s] G)|
      apply ArithmeticPairDeductions.right_bound].
   - eapply transitive;[apply ArithmeticFusedContextRecovery.data_cover;unfold ArithmeticFusedFutureAnchor.floor;
       apply ArithmeticAdditionCancellation.extend_right|].
     exact (ArithmeticFusedFutureObserverChoice.context_input G (origin s) (worker s) (width s) (bound s) (price s) (duration s) (data s)). }
 eapply transitive;[exact hs|eapply transitive;[apply ArithmeticTypingOffsetModels.source_scope_bound;
   exact (ArithmeticFusedFutureWindow.prefix G s v started)|apply ArithmeticAdditionCancellation.extend_right]].
Defined.
Definition numerical G s v a (started:derives G (start s v)):
 derives G (And (ArithmeticFusedFutureInsertionEnvelope.band (seed s) a (seed s))
 (Not (Le (seed s) (data s)))).
Proof.
 apply and_intro;[apply ArithmeticFusedFutureInsertionEnvelope.enter,reflexive|apply imp_intro].
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply transitive;[apply under;exact (wider G s v started)|apply here].
Defined.
Definition needs_context G s next X (replay:derives G (start s next)) (destination:derives G (Eq (context next) X)):
 derives G (Le X (data s)).
Proof. eapply left_equality;[exact destination|exact (physical _ _ _ replay)]. Defined.
End ArithmeticFusedCapturedReturnFrame.
Print Assumptions ArithmeticFusedCapturedReturnFrame.numerical.
Print Assumptions ArithmeticFusedCapturedReturnFrame.needs_context.
