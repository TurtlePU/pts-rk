(** The node bound uses only the two output scopes and the physical frame. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureInsertions ArithmeticFusedInsertionPaths
 ArithmeticFusedGradedResult ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetModels
 ArithmeticOffsetSubstitutionCarrier ArithmeticFusedZeroSelection.
Module ArithmeticFusedOuterNeutralScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].

Definition node_bound_scoped G s v u V (h:derives G (start s v))
 (su:derives G (ArithmeticTypingOffsetOrigin.type_scope (target s) (depth v) u))
 (sv:derives G (ArithmeticTypingOffsetOrigin.type_scope (target s) (depth v) V)):
 derives G (Le (ArithmeticFusedGradedResult.root (local s v) u V) (ArithmeticFusedInsertionPaths.limit (worlds s v))).
Proof.
 pose proof (ArithmeticFusedFutureGuardedLeaves.context_scope G s v h) as cx.
 assert (m:derives G (ArithmeticTypingOffsetSetup.conditions (target s)))
   by (field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h))))).
 assert (fit:forall x,derives G (ArithmeticTypingOffsetOrigin.type_scope (target s) (depth v) x)->
   derives G (Le x (ArithmeticFusedInsertionPaths.box (worlds s v)))).
 { intros x sc;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Scope [depth v;x] 1 sc)|].
   eapply transitive;[exact (ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m))|].
   eapply transitive;[|apply ArithmeticDigitBounds.extend_left];unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick. }
 assert (fit_context:forall i,derives G (Le (nth i [depth v;context v] Zero) (ArithmeticFusedInsertionPaths.box (worlds s v)))).
 { intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Context [depth v;context v] i cx)|].
   eapply transitive;[exact (ArithmeticTypingOffsetModels.scope_context_bound _ _ m)|].
   eapply transitive;[|apply ArithmeticDigitBounds.extend_left];unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick. }
 apply ArithmeticFusedInsertionPaths.node_bound;[apply zero|eapply transitive;[exact (fit_context 0)|apply ArithmeticAdditionCancellation.extend_right]|
   exact (fit_context 1)|exact (fit u su)|exact (fit V sv)].
Defined.

End ArithmeticFusedOuterNeutralScope.
Print Assumptions ArithmeticFusedOuterNeutralScope.node_bound_scoped.
