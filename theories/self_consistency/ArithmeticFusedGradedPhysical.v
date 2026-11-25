(** Enter and lift the graded lookup state in the selected physical frame.
    All recovery bounds come from the frame and actual annotation offset. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin
 ArithmeticTypedEnvironmentSyntax ArithmeticScopeCarrier ArithmeticShiftEnvelopes
 ArithmeticFusedFutureAnchor ArithmeticFusedFutureEntry ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow
 ArithmeticFusedEnvironmentWidth ArithmeticFusedPhysicalPrices ArithmeticFusedGradedLookup
 ArithmeticFusedGradedBinder ArithmeticFusedGradedFunding.
Module ArithmeticFusedGradedPhysical.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Q := ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W := ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module R := ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module L := ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module F := ArithmeticFusedGradedFunding.ArithmeticFusedGradedFunding.
Module B := ArithmeticFusedGradedBinder.ArithmeticFusedGradedBinder.
Local Abbreviation ext := (binary StructuralCodes.GExtend).
Local Abbreviation price_of s := (ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Abbreviation grade_limit s := (Add (bound s) (duration s)).
Local Ltac field H := first [exact H|exact (and_left _ _ _ H)|let J:=constr:(and_right _ _ _ H) in field J].

Definition enter G s v w Z (ready:R.ready G s v w Z) p X e
 (prefix:derives G (ArithmeticFusedFutureAnchor.start (target s) (depth v) (context v) p X e
   (ArithmeticFusedPhysicalPrices.prefix_bound s))) :
 derives G (L.state (target s) (F.seed s) Zero (Add (depth v) p) X).
Proof.
 eapply L.enter;[field prefix|eapply L.room_at;[apply zero|exact (F.maximum G s v w Z ready)]| |].
 - field (and_left _ _ _ (and_right _ _ _ prefix)).
 - eapply transitive;[field prefix|apply ArithmeticAdditionCancellation.extend_right].
Defined.

Definition lift G s v w Z (ready:R.ready G s v w Z) root reach g n D d I k X A V rank i t C u C'
 (P:=W.Parameters (target s) root reach (price_of s))
 (world:derives G (W.world P d I n D k X)) (horizon:derives G (Le reach (duration s)))
 (parent:derives G (L.state (target s) (F.seed s) g (Add n d) X))
 (grade:derives G (Le (Succ g) (grade_limit s)))
 (source:derives G (fact (Q.scope_table (target s)) (Succ (Q.scope_bound (target s))) Context [Succ n;ext D A]))
 (nf:derives G (fact (Q.src_aux (target s)) (Succ (Q.src_bound (target s)))
   (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]))
 (shifted:derives G (ArithmeticTypingOffsetOrigin.offset (target s) k d A V))
 (bn:derives G (Le n (price_of s))) (bA:derives G (Le A (price_of s)))
 (r:derives G (fact (Q.src_original (target s)) (Succ (Q.src_bound (target s))) Natural [rank;i]))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout (target s))
   (Add n d) X V (unary StructuralCodes.TSort rank)))
 (subject:derives G (ArithmeticTypingOffsetOrigin.offset (target s) (Succ k) d t u))
 (classifier:derives G (ArithmeticTypingOffsetOrigin.offset (target s) (Succ k) d C C')) :
 derives G (And (W.possible P (Succ n) (ext D A) t C d I (Succ k) (ext X V) u C')
   (L.state (target s) (F.seed s) (Succ g) (Add (Succ n) d) (ext X V))).
Proof.
 pose proof (ArithmeticFusedFutureWindow.prefix G s v (R.facts ready R.Started)) as m.
 assert (bd:derives G (Le d (duration s))) by (eapply transitive;[field (and_left _ _ _ world)|exact horizon]).
 assert (bv:derives G (Le V (F.seed s))).
 { eapply transitive;[exact (B.shift_price G P n D d I k X A V (duration s) m world source shifted horizon bn bA)|
     apply ArithmeticDigitBounds.extend_left]. }
 assert (depth:derives G (Le (Add n d) (F.seed s))).
 { apply ArithmeticAdditionOrder.monotone.
   - eapply transitive;[exact bn|exact (ArithmeticFusedPhysicalPrices.allowance_prefix G s v w Z ready)].
   - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
     apply ArithmeticShiftEnvelopes.input_envelope.
     eapply transitive;[exact bd|eapply transitive;[apply ArithmeticDigitBounds.extend_left|
       apply ArithmeticAdditionCancellation.extend_right]]. }
 pose proof (F.declaration_room G s v w Z ready) as reserves.
 eapply (B.lift G P (F.seed s) g (grade_limit s) n D d I k X A V (ArithmeticScopeCarrier.scope_limit (F.seed s))
   rank i t C u C' m world parent (F.maximum G s v w Z ready));
   [exact (ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticOrderDeductions.successor_right _ _ _ (reflexive G g)) grade)
   |exact source|exact nf|exact shifted|apply ArithmeticScopeCarrier.field_limit;assumption
   |exact (and_left _ _ _ reserves)|exact (and_right _ _ _ reserves)
   |exact bv|exact bn|exact bA|exact r|exact typed|exact subject|exact classifier].
Defined.
End ArithmeticFusedGradedPhysical.
Print Assumptions ArithmeticFusedGradedPhysical.enter.
Print Assumptions ArithmeticFusedGradedPhysical.lift.
