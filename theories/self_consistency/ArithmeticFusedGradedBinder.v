(** Lift an actual retained insertion while preserving the bound needed
    to lift it again. The annotation's typing is the strict source premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax
 ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticCallCongruence
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetTransport ArithmeticTypingOffsetReamount
 ArithmeticTypingOffsetOrigin ArithmeticOffsetContextBounds ArithmeticOffsetShiftEnvelopes
 ArithmeticScopePolynomialRecovery ArithmeticRawNormalRecoverySyntax ArithmeticFusedFutureEntry
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertionBinder ArithmeticFusedScopedBinder
 ArithmeticFusedBinderAllowance ArithmeticFusedGradedLookup.
Module ArithmeticFusedGradedBinder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module W := ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q := ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module L := ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module A := ArithmeticFusedBinderAllowance.ArithmeticFusedBinderAllowance.
Local Abbreviation valid P := (ArithmeticTypingOffsetSetup.conditions (W.core P)).
Local Abbreviation ctx P n D := (fact (Q.scope_table (W.core P)) (Succ (Q.scope_bound (W.core P))) Context [n;D]).
Local Abbreviation off P := (ArithmeticTypingOffsetOrigin.offset (W.core P)).
Local Abbreviation normal P n A := (fact (Q.src_aux (W.core P)) (Succ (Q.src_bound (W.core P)))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]).
Local Abbreviation ext := (binary StructuralCodes.GExtend).
Local Ltac field H := first [exact H|exact (and_left _ _ _ H)|let J:=constr:(and_right _ _ _ H) in field J].
Definition annotation_limit h price := Exp (ArithmeticOffsetShiftEnvelopes.exponent h price price).

Definition shift_price G P n D d I k X B V h (m:derives G (valid P))
 (world:derives G (W.world P d I n D k X)) (source:derives G (ctx P (Succ n) (ext D B)))
 (shifted:derives G (off P k d B V)) (horizon:derives G (Le (W.reach P) h))
 (bn:derives G (Le n (W.price P))) (bB:derives G (Le B (W.price P))) :
 derives G (Le V (annotation_limit h (W.price P))).
Proof.
 pose (q:=ArithmeticTypingOffsetReamount.at_amount (W.core P) d I).
 pose proof (and_right _ _ _ world) as w.
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ m w) as mq.
 pose proof (ArithmeticTypingOffsetSetup.context_conditions _ q mq) as mc.
 assert (hv:derives G (ArithmeticPairEnvelope.envelope (ArithmeticOffsetShiftEnvelopes.exponent d n B) V)).
 { eapply (ArithmeticOffsetContextBounds.offset_envelope G (Q.contexts q) n k B V).
   - exact mc.
   - eapply ArithmeticTypingOffsetTransport.cutoff; [exact mq|field w].
   - eapply ArithmeticOffsetContextBounds.declaration; [exact mc|exact source].
   - exact shifted. }
 unfold annotation_limit; eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|].
 eapply ArithmeticCallEnvelope.enlarge; [|exact hv].
 apply ArithmeticOffsetShiftEnvelopes.monotone; [eapply transitive;[field (and_left _ _ _ world)|exact horizon]|exact bn|exact bB].
Defined.

Definition lift G P seed g h n D d I k X B V size rank i t C u C'
 (m:derives G (valid P)) (world:derives G (W.world P d I n D k X))
 (parent:derives G (L.state (W.core P) seed g (Add n d) X))
 (fund:derives G (L.room (W.core P) seed h)) (grade:derives G (Le g h))
 (source:derives G (ctx P (Succ n) (ext D B)))
 (nf:derives G (normal P n B)) (shifted:derives G (off P k d B V))
 (head:derives G (Le (invoke Scope [Add n d;V]) size))
 (scope_room:derives G (Le (ArithmeticScopePolynomialRecovery.capacity size) (Q.src_bound (W.core P))))
 (normal_room:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit size) (Q.src_bound (W.core P))))
 (bv:derives G (Le V seed)) (bn:derives G (Le n (W.price P))) (bB:derives G (Le B (W.price P)))
 (r:derives G (fact (Q.src_original (W.core P)) (Succ (Q.src_bound (W.core P))) Natural [rank;i]))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout (W.core P))
   (Add n d) X V (unary StructuralCodes.TSort rank)))
 (subject:derives G (off P (Succ k) d t u)) (classifier:derives G (off P (Succ k) d C C')) :
 derives G (And (W.possible P (Succ n) (ext D B) t C d I (Succ k) (ext X V) u C')
   (L.state (W.core P) seed (Succ g) (Add (Succ n) d) (ext X V))).
Proof.
 pose proof (L.parent_input _ _ _ _ _ _ m (L.room_at _ _ _ _ _ grade fund) parent) as p.
 assert (fit:derives G (Le V (A.cap seed g))).
 { eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|apply A.seed_envelope;exact bv]. }
 pose proof (ArithmeticFusedScopedBinder.lift _ P (A.cap seed g) n D d I k X B V size rank i t C u C'
   m world p source nf shifted head scope_room normal_room fit bn bB r typed subject classifier) as next.
 apply and_intro; [exact (and_left _ _ _ next)|apply and_intro;[|exact (and_right _ _ _ next)]].
 unfold A.head,ArithmeticPairEnvelope.envelope.
 eapply left_equality; [|exact (A.extend _ _ _ _ _ _ (and_left _ _ _ parent) bv)].
 apply addition; [|apply eq_reflexivity].
 apply ArithmeticCallCongruence.call_two_equal; [apply symmetry,ArithmeticSuccessorDeductions.left_successor|apply eq_reflexivity].
Defined.
End ArithmeticFusedGradedBinder.
Print Assumptions ArithmeticFusedGradedBinder.shift_price.
Print Assumptions ArithmeticFusedGradedBinder.lift.
