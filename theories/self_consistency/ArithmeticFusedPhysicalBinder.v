(** Recover a physically shifted declaration in the small observer before
    traversing an arbitrary terminal insertion. The recovery reserves concern
    actual query codes; no intermediate typing or normality is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticTypedEnvironmentSyntax
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetScope
 ArithmeticNormalOffsetTransfer ArithmeticRawNormalRecovery ArithmeticRawNormalRecoverySyntax
 ArithmeticScopePolynomialRecovery ArithmeticContextConstructors ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetOrigin
 ArithmeticFusedFutureEntry ArithmeticFusedFutureAnchor ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertionBinder.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticNumeralDeductions
 ArithmeticCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticShiftEnvelopes ArithmeticOffsetShiftEnvelopes
 ArithmeticDigitBounds ArithmeticFusedContextRecovery ArithmeticContextLookupModelSyntax.
Module ArithmeticFusedPhysicalBinder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation nf P n A:=(fact (Q.src_aux P) (Succ (Q.src_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]).
Local Abbreviation ctx P n D:=(fact (Q.scope_table P) (Succ (Q.scope_bound P)) Context [n;D]).
Local Abbreviation ext:=(binary StructuralCodes.GExtend).
Local Abbreviation sort:=(unary StructuralCodes.TSort).
Local Abbreviation ty P:=(ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout P)).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let Z:=constr:(and_right _ _ _ H) in field Z].

Definition extension_envelope G B n X V
 (bn:derives G (Le (Succ n) B)) (bx:derives G (Le X B)) (bv:derives G (Le V B))
 (tag:derives G (Le (atom StructuralCodes.GExtend) B)):
 derives G (Le (invoke Context [Succ n;ext X V]) (ArithmeticOffsetShiftEnvelopes.limit B)).
Proof.
 pose (e:=ArithmeticShiftEnvelopes.exponent (ArithmeticOffsetShiftEnvelopes.seed B) (ArithmeticOffsetShiftEnvelopes.seed B)).
 assert (fields:forall x,derives G (Le x B)->derives G (ArithmeticPairEnvelope.envelope e x)) by
   (intros x h;apply ArithmeticShiftEnvelopes.field_envelope;eapply transitive;[exact h|apply ArithmeticAdditionCancellation.extend_right]).
 change (derives G (Le (invoke Context [Succ n;ext X V])
   (Exp (ArithmeticCallEnvelope.level 3 (ArithmeticCallEnvelope.level 2 e))))).
 apply ArithmeticCallEnvelope.call_bound.
 - eapply transitive;[apply ArithmeticShiftEnvelopes.small|apply ArithmeticCallEnvelope.level_increases].
 - split;[eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.level_increases|exact (fields _ bn)]|].
   split;[|exact tt]. apply ArithmeticPairEnvelope.pair_envelope.
   + eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.level_increases with (k:=1)|exact (fields _ tag)].
   + apply ArithmeticPairEnvelope.pair_envelope;[exact (fields _ bx)|exact (fields _ bv)].
Defined.

Definition context_reserve G c n X V
 (head:derives G (Le (invoke Context [n;X]) c)) (bv:derives G (Le V c)):
 derives G (Le (invoke Context [Succ n;ext X V]) (ArithmeticFusedFutureAnchor.floor c)).
Proof.
 pose (B:=ArithmeticFusedContextRecovery.capacity c).
 assert (bc:derives G (Le c B)) by apply ArithmeticAdditionCancellation.extend_right.
 eapply transitive with (t:=ArithmeticOffsetShiftEnvelopes.limit B).
 - apply extension_envelope.
   + eapply transitive;[|exact bc]. eapply transitive;[|exact head].
     eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
   + eapply transitive;[|exact bc]. eapply transitive;[exact (ArithmeticCallBounds.call_field G Context [n;X] 1)|exact head].
   + exact (transitive _ _ _ _ bv bc).
   + eapply transitive;[|exact bc]. eapply transitive;[|exact head].
     eapply transitive;[|apply ArithmeticPairDeductions.tag_bound].
     apply ArithmeticNumeralDeductions.order;cbn;lia.
 - unfold ArithmeticFusedFutureAnchor.floor;fold B.
   eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
   unfold ArithmeticContextLookupModelSyntax.completion_limit.
   eapply transitive;[exact (ArithmeticCallBounds.call_field G Lookup [B;B;ArithmeticOffsetShiftEnvelopes.limit B] 2)|apply ArithmeticDigitBounds.extend_left].
Defined.

Definition recover G P n k p A V D (m:derives G (valid P))
 (cutoff:derives G (Le k n)) (amount:derives G (Le p (Q.amount P)))
 (normal:derives G (nf P n A)) (shifted:derives G (off P k p A V))
 (head:derives G (Le (invoke Scope [Add n p;V]) D))
 (scope_room:derives G (Le (ArithmeticScopePolynomialRecovery.capacity D) (Q.src_bound P)))
 (normal_room:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit D) (Q.src_bound P))):
 derives G (nf P (Add n p) V).
Proof.
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions G P m) as ms.
 pose proof (ArithmeticTypingOffsetModels.coherence_conditions G P m) as mc.
 pose proof (ArithmeticTypingOffsetModels.input_original G P m) as mi.
 pose proof (ArithmeticTypingOffsetSetup.source_original G P m) as mo.
 pose proof (ArithmeticTypingOffsetSetup.source_auxiliary G P m) as mn.
 pose proof (ArithmeticTypingOffsetModels.scope_input_fact G P Scope [n;A] m
   (ArithmeticTypingOffsetCarrier.normal_subject G P n A m normal)) as scoped.
 pose proof (transitive _ _ _ _ amount (ArithmeticTypingOffsetModels.amount_input_bound G P m)) as bp.
 pose proof (ArithmeticOffsetScope.scope_offset G _ _ _ n k p A V mc mi
   (ArithmeticOffsetSubstitutionSetup.offset_capacity G _ ms)
   (ArithmeticOffsetSubstitutionSetup.offset_scope_capacity G _ ms) bp cutoff scoped shifted) as sv.
 pose proof (ArithmeticScopePolynomialRecovery.recover G _ _ _ _ D (Add n p) V
   (ArithmeticOffsetShiftCoherenceSetup.completion_model G _ mc) mo scope_room sv head) as low_scope.
 eapply (ArithmeticRawNormalRecovery.recover G true (Q.out_aux_bound P) (Q.out_original P)
   (Succ (Q.out_bound P)) (Q.out_aux P) (Q.src_bound P) (Q.src_original P)
   (Q.src_bound P) (Q.src_aux P) D (Add n p) V);
   [exact (ArithmeticTypingOffsetSetup.target_auxiliary G P m)|exact mo|exact mn
   |exact normal_room| |exact low_scope|exact head].
 exact (ArithmeticNormalOffsetTransfer.construct G true
   (ArithmeticOffsetSubstitutionSetup.coherence (Q.substitutions P))
   (ArithmeticOffsetSubstitutionSetup.source_bound (Q.substitutions P))
   (ArithmeticOffsetSubstitutionSetup.source_table (Q.substitutions P))
   (Q.src_bound P) (Q.src_original P) (Q.src_bound P) (Q.src_aux P)
   (Q.out_bound P) (Q.out_original P) (Q.out_aux_bound P) (Q.out_aux P) n k p A V
   mc mi mo (ArithmeticTypingOffsetModels.source_input_bound G P m) mn
   (ArithmeticTypingOffsetModels.target_original G P m) (ArithmeticTypingOffsetSetup.target_auxiliary G P m)
   (ArithmeticOffsetSubstitutionSetup.offset_capacity G _ ms)
   (ArithmeticOffsetSubstitutionSetup.offset_scope_capacity G _ ms)
   (ArithmeticTypingOffsetSetup.normal_syntax_capacity G P m)
   (ArithmeticTypingOffsetSetup.normal_auxiliary_capacity G P m) cutoff scoped normal bp shifted).
Defined.

Definition declaration G P n D p X e data A V size
 (prefix:derives G (ArithmeticFusedFutureAnchor.start P n D p X e data))
 (normal:derives G (nf P n A)) (shifted:derives G (off P Zero p A V))
 (head:derives G (Le (invoke Scope [Add n p;V]) size))
 (scope_room:derives G (Le (ArithmeticScopePolynomialRecovery.capacity size) (Q.src_bound P)))
 (normal_room:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit size) (Q.src_bound P)))
 (value_data:derives G (Le V data)):
 derives G (And (nf P (Add n p) V) (ctx P (Succ (Add n p)) (ext X V))).
Proof.
 pose proof (and_left _ _ _ prefix) as m.
 pose proof (ArithmeticFusedFutureAnchor.construct G P n D p X e data prefix) as anchor.
 assert (bp:derives G (Le p (Q.amount P))) by
   (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field prefix]).
 pose proof (recover G P n Zero p A V size m (zero _ _) bp normal shifted head scope_room normal_room) as nv.
 apply and_intro;[exact nv|].
 eapply ArithmeticContextConstructors.extension;
   [exact (ArithmeticTypingOffsetModels.scope_original G P m)|field anchor
   |exact (ArithmeticTypingOffsetCarrier.normal_subject G P (Add n p) V m nv)|].
 eapply transitive;[eapply context_reserve;[field prefix|exact value_data]|field prefix].
Defined.

Definition terminal G P r n D p X e price data A V size d I k Y Z g i
 (prefix:derives G (ArithmeticFusedFutureAnchor.start P n D p X e data))
 (normal:derives G (nf P n A)) (shifted:derives G (off P Zero p A V))
 (head:derives G (Le (invoke Scope [Add n p;V]) size))
 (scope_room:derives G (Le (ArithmeticScopePolynomialRecovery.capacity size) (Q.src_bound P)))
 (normal_room:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit size) (Q.src_bound P)))
 (value_data:derives G (Le V data))
 (bn:derives G (Le (Add n p) price)) (bv:derives G (Le V price))
 (world:derives G (W.world (W.Parameters P r e price) d I (Add n p) X k Y))
 (image:derives G (off P k d V Z))
 (grade:derives G (fact (Q.src_original P) (Succ (Q.src_bound P)) Natural [g;i]))
 (typed:derives G (ty P (Add (Add n p) d) Y Z (sort g))):
 derives G (W.world (W.Parameters P r e price) d I (Succ (Add n p)) (ext X V) (Succ k) (ext Y Z)).
Proof.
 pose proof (and_left _ _ _ prefix) as m.
 pose proof (declaration G P n D p X e data A V size prefix normal shifted head scope_room normal_room value_data) as recovered.
 eapply W.lift;[exact m|exact world| |field recovered|exact image|exact bn|exact bv].
 eapply ArithmeticFusedFutureInsertionBinder.extend;
   [exact m|field world|field recovered|exact image|field recovered|exact grade|exact typed].
Defined.
End ArithmeticFusedPhysicalBinder.
Print Assumptions ArithmeticFusedPhysicalBinder.context_reserve.
Print Assumptions ArithmeticFusedPhysicalBinder.recover.
Print Assumptions ArithmeticFusedPhysicalBinder.declaration.
Print Assumptions ArithmeticFusedPhysicalBinder.terminal.
