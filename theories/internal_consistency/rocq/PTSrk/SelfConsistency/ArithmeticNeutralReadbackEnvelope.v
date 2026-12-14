(** Fixed elementary bounds for the literal neutral-application script.
    One budget increment covers its three pairing layers. Recursion will
    consume one such increment per leading expansion, using the exact count. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticTreeCodes ArithmeticCheckerProgram
 ArithmeticNormalizedProgram ArithmeticNumeralDeductions ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticQuoteSlack
 ArithmeticExponentLaws ArithmeticHeadReadbackEnvelope.
Module ArithmeticNeutralReadbackEnvelope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope.
Definition three_layers G B j : derives G (Le (level 3 (exponent B j)) (exponent B (Succ j))).
Proof.
 eapply transitive;[apply ArithmeticQuoteSlack.three_layers|].
 apply ArithmeticExponentLaws.monotone,ArithmeticQuoteSlack.ambient_six_gap.
 eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|apply reflexive].
Defined.
Definition smaller G B j x y (HX:derives G (Le x y)) (HY:derives G (envelope (exponent B j) y)) :
 derives G (envelope (exponent B j) x).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact HX|exact HY]. Defined.
Definition literal G B j tag : derives G (envelope (exponent B j) (atom tag)).
Proof. apply ArithmeticQuoteSlack.literal;[destruct tag;cbn;lia|apply small]. Defined.
Definition unary_step G B j tag x (HX:derives G (envelope (exponent B j) x)) :
 derives G (envelope (exponent B (Succ j)) (unary tag x)).
Proof.
 eapply enlarge with (e:=level 1 (exponent B j)).
 - eapply transitive;[|apply three_layers]. eapply transitive;apply next_increases.
 - apply pair_envelope;[apply literal|exact HX].
Defined.
Definition binary_step G B j tag x y
 (HX:derives G (envelope (exponent B j) x)) (HY:derives G (envelope (exponent B j) y)) :
 derives G (envelope (exponent B (Succ j)) (binary tag x y)).
Proof.
 eapply enlarge with (e:=level 2 (exponent B j)).
 - eapply transitive;[apply next_increases|apply three_layers].
 - apply pair_envelope;[eapply enlarge;[apply next_increases|apply literal]|apply pair_envelope;assumption].
Defined.
Definition atomic_application G B j a du
 (HA:derives G (envelope (exponent B j) a)) (HU:derives G (envelope (exponent B j) du)) :
 derives G (envelope (exponent B (Succ j)) (unary CVar (binary TApp a du))).
Proof.
 eapply enlarge;[apply three_layers|].
 apply pair_envelope;[eapply enlarge;[exact (level_increases 2 G (exponent B j))|apply literal]|].
 apply pair_envelope;[eapply enlarge;[apply next_increases|apply literal]|apply pair_envelope;assumption].
Defined.
Definition weak_function G B j w (HW:derives G (envelope (exponent B j) w)) :
 derives G (envelope (exponent B (Succ j)) (unary SAppLeft w)).
Proof. apply unary_step;exact HW. Defined.
Definition lifted_expansion G B j w d
 (HW:derives G (envelope (exponent B j) w)) (HD:derives G (envelope (exponent B j) d)) :
 derives G (envelope (exponent B (Succ j)) (binary CConversion (unary SAppLeft w) d)).
Proof.
 eapply enlarge;[apply three_layers|].
 apply pair_envelope;[eapply enlarge;[exact (level_increases 2 G (exponent B j))|apply literal]|].
 apply pair_envelope;[apply pair_envelope;[apply literal|exact HW]|].
 eapply enlarge;[apply next_increases|exact HD].
Defined.
Definition readback_head G B j n t d v (HJ:derives G (Le j B))
 (HN:derives G (envelope (exponent B j) n)) (HT:derives G (envelope (exponent B j) t))
 (HD:derives G (envelope (exponent B j) d)) (HV:derives G (envelope (exponent B j) v)) :
 derives G (Le (query ReadN [n;t;d;v]) (limit B)).
Proof.
 apply call_bound.
 - eapply transitive;[|apply small]. exact (ArithmeticNumeralDeductions.order 6 5 ltac:(lia) _).
 - split;[|split;[|split;[|split;[|exact tt]]]];
   eapply enlarge;first [apply monotone;exact HJ|assumption].
Defined.
Definition weak_head G B j n t w u (HJ:derives G (Le j B))
 (HN:derives G (envelope (exponent B j) n)) (HT:derives G (envelope (exponent B j) t))
 (HW:derives G (envelope (exponent B j) w)) (HU:derives G (envelope (exponent B j) u)) :
 derives G (Le (query WeakTarget [n;t;w;u]) (limit B)).
Proof.
 apply call_bound.
 - eapply transitive;[|apply small]. exact (ArithmeticNumeralDeductions.order 6 5 ltac:(lia) _).
 - split;[|split;[|split;[|split;[|exact tt]]]];
   eapply enlarge;first [apply monotone;exact HJ|assumption].
Defined.
End ArithmeticNeutralReadbackEnvelope.
Print Assumptions ArithmeticNeutralReadbackEnvelope.atomic_application.
Print Assumptions ArithmeticNeutralReadbackEnvelope.lifted_expansion.
Print Assumptions ArithmeticNeutralReadbackEnvelope.readback_head.
Print Assumptions ArithmeticNeutralReadbackEnvelope.weak_head.
