(** One more weakening, using the previous compact substitution in its
    original carrier. All four checker capacities stay fixed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftZero ArithmeticOffsetShiftCoherence
 ArithmeticRawSubstitutionStatic ArithmeticRawSubstitutionCompaction ArithmeticSubstitutionLower.
Module ArithmeticFusedSymbolicLowerOffsetStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionCarrier.ArithmeticOffsetSubstitutionCarrier.
Definition zero_value G P j k u t s v h x (m:derives G (conditions P))
 (src:derives G (fact (source_table P)(Succ(source_bound P)) Substitute [j;u;t;s]))
 (v0:derives G (offset P k Zero u v))(h0:derives G (offset P k Zero t h))(x0:derives G (offset P k Zero s x)):
 derives G (output P (Add j Zero) v h x).
Proof.
 eapply ArithmeticFactTransport.transport;[|exact (source_fact G P Substitute [j;u;t;s] m src)].
 split;[apply symmetry,arithmetic,addition_zero|split;[|split;[|split;[|exact tt]]]];
 apply symmetry;
 [exact (ArithmeticOffsetShiftZero.zero_identity G (coherence P)k u v (coherence_conditions G P m)v0)
 |exact (ArithmeticOffsetShiftZero.zero_identity G (coherence P)k t h (coherence_conditions G P m)h0)
 |exact (ArithmeticOffsetShiftZero.zero_identity G (coherence P)k s x (coherence_conditions G P m)x0)].
Qed.
Definition advance G P n j k u t s d v h x v1 h1 x1 (m:derives G(conditions P))(fit:derives G(Le d(source_bound P)))
 (kj:derives G(Le k j))(jn:derives G(Le j n))
 (su:derives G(fact(source_table P)(Succ(source_bound P)) Scope [n;u]))
 (st:derives G(fact(source_table P)(Succ(source_bound P)) Scope [Succ n;t]))
 (hp:derives G(output P (Add j d) v h x))
 (v0:derives G(offset P k d u v))(h0:derives G(offset P k d t h))(x0:derives G(offset P k d s x))
 (nv:derives G(offset P k(Succ d)u v1))(nh:derives G(offset P k(Succ d)t h1))(nx:derives G(offset P k(Succ d)s x1)):
 derives G(output P (Add j(Succ d))v1 h1 x1).
Proof.
 pose (kn:=transitive _ _ _ _ kj jn). pose (sv:=offset_scope G P n k d u v m fit kn su v0).
 assert (sh:derives G(fact (raw_source_table P)(Succ(raw_source_bound P)) Scope [Succ(Add n d);h])).
 { eapply two_equal;[apply ArithmeticSuccessorDeductions.left_successor|apply eq_reflexivity|].
   exact (offset_scope G P (Succ n) k d t h m fit (successor_right G k n kn) st h0). }
 pose (jd:=ArithmeticAdditionOrder.left_monotone G j n d jn).
 pose (mq:=ArithmeticRawSubstitutionStatic.ready G (raw P)(Add n d)v (raw_static G P m)sv).
 pose (hc:=and_right _ _ _ (ArithmeticRawSubstitutionCompaction.compact G (ArithmeticRawSubstitutionStatic.specialize (raw P)(Add n d)v)
 (target_bound P)(target_table P)(Add j d)h x mq (target_model G P m)jd sh hp)).
 pose (adj:=fun a b c=>ArithmeticOffsetShiftCoherence.adjacent G (coherence P) k d a b c (coherence_conditions G P m)).
 eapply ArithmeticFactTransport.transport;[|exact (ArithmeticSubstitutionLower.substitute_transport G (compact_bound P)(compact_table P)
 (scope_bound P)(scope_table P)(shift_bound P)(shift_table P)(target_bound P)(target_table P)
 (Add n d)(Add j d)k v v1 h x x1 h1 (compact_model G P m)(scope_model G P m)(shift_model G P m)(target_model G P m)
 (scope_capacity G P m)(shift_capacity G P m)(target_capacity G P m)(transitive _ _ _ _ kj (ArithmeticAdditionCancellation.extend_right G j d))jd
 (compact_fact G P Scope [Succ(Add n d);h]m sh)(scope_fact G P Scope [Add n d;v]m sv)
 (shift_fact G P Shift [k;v;v1]m(adj u v v1 v0 nv))hc (shift_fact G P Shift [k;x;x1]m(adj s x x1 x0 nx))
 (shift_fact G P Shift [k;h;h1]m(adj t h h1 h0 nh)))].
 split;[apply symmetry,arithmetic,addition_successor|repeat first [split|apply eq_reflexivity|exact tt]].
Qed.
End ArithmeticFusedSymbolicLowerOffsetStep.
Print Assumptions ArithmeticFusedSymbolicLowerOffsetStep.advance.
