(** One leading expansion lifts the actual weak witness through application.
    Its original scope guard is retained; one budget/count successor suffices. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticSuccessorDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticWeakReadbackConstructors
 ArithmeticHeadReadbackEnvelope ArithmeticNeutralReadbackEnvelope ArithmeticReadbackTraceProgram ArithmeticReadbackTraceBounds
 ArithmeticReadbackTraceConstructors ArithmeticReadbackTraceBudget ArithmeticReadbackCostProgram ArithmeticReadbackCostConstructors ArithmeticNeutralTraceOutput.
Module ArithmeticNeutralTraceExpansion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
 ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceBudget.ArithmeticReadbackTraceBudget
 ArithmeticNeutralTraceOutput.ArithmeticNeutralTraceOutput.
Definition value G B i q M R m T W U Z K n f s w u v d l
 (MT:derives G (model M R m T (Succ M)))
 (MU:derives G (ArithmeticReadbackTraceProgram.model W T (Succ M) U))
 (MK:derives G (ArithmeticReadbackCostProgram.model Z T (Succ M) K))
 (HM:derives G (Le (ArithmeticHeadReadbackEnvelope.limit B) M))
 (HC:derives G (Le (trace_limit B) W)) (HZ:derives G (Le (cost_limit B) Z))
 (HI:derives G (Le (Succ i) B)) (HQ:derives G (Le (Succ q) B)) (Hsmall:derives G (Le i q))
 (BN:derives G (envelope (exponent B i) n)) (BF:derives G (envelope (exponent B i) f))
 (BS:derives G (envelope (exponent B i) s)) (BU:derives G (envelope (exponent B i) u))
 (BW:derives G (envelope (exponent B i) w))
 (HW:derives G (fact T (Succ M) WeakTarget [n;f;w;s]))
 (HU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u]))
 (HD:derives G (envelope (exponent B q) d))
 (HF:derives G (ArithmeticReadbackTraceProgram.fact W U true (exponent B (Succ i)) n (binary TApp s u) d v))
 (HL:derives G (Le (Succ l) B)) (CF:derives G (ArithmeticReadbackCostProgram.fact Z K true d l)) :
 derives G (result B W U Z K (Succ i) n (binary TApp f u) (Succ q) (Succ l) v).
Proof.
 pose proof (ArithmeticNeutralReadbackEnvelope.binary_step G B i TApp f u BF BU) as BT.
 pose proof (ArithmeticNeutralReadbackEnvelope.binary_step G B i TApp s u BS BU) as BSU.
 pose proof (ArithmeticNeutralReadbackEnvelope.weak_function G B i w BW) as BWU.
 assert (BNI:derives G (envelope (exponent B (Succ i)) n)) by
  (eapply enlarge;[apply monotone;apply ArithmeticOrderDeductions.successor_right,reflexive|exact BN]).
 assert (WF:derives G (fact T (Succ M) WeakTarget [n;binary TApp f u;unary SAppLeft w;binary TApp s u])).
 { eapply ArithmeticWeakReadbackConstructors.function;[exact MT|exact HW|exact HU|].
   eapply transitive;[exact (ArithmeticNeutralReadbackEnvelope.weak_head G B (Succ i) n (binary TApp f u) (unary SAppLeft w) (binary TApp s u) HI BNI BT BWU BSU)|exact HM]. }
 assert (ED:derives G (envelope (exponent B (Succ q)) (binary CConversion (unary SAppLeft w) d))).
 { apply ArithmeticNeutralReadbackEnvelope.lifted_expansion;[eapply enlarge;[apply monotone;exact Hsmall|exact BW]|exact HD]. }
 pose proof (ArithmeticReadbackTraceBounds.root_bounds G true W T (Succ M) U (exponent B (Succ i)) n (binary TApp s u) d v MU HF) as BR.
 assert (BG:derives G (ArithmeticReadbackTraceBounds.bounds (exponent B (Succ i)) n (binary TApp f u) v)).
 { apply and_intro;[exact BNI|apply and_intro;[exact BT|eapply and_right;eapply and_right;exact BR]]. }
 eapply introduce;[exact ED| |].
 - eapply ArithmeticReadbackTraceConstructors.expansion;[exact MU|exact WF|exact HF|exact BT|exact BWU|].
   exact (trace_head G B true (Succ i) (Succ q) W n (binary TApp f u) (binary CConversion (unary SAppLeft w) d) v HI HQ HC BG ED).
 - eapply ArithmeticReadbackCostConstructors.expansion;[exact MK|exact CF|].
   exact (cost_head G B true Z (binary CConversion (unary SAppLeft w) d) (Succ l) HZ (certificate_bound G B (Succ q) _ HQ ED) HL).
Defined.
End ArithmeticNeutralTraceExpansion.
Print Assumptions ArithmeticNeutralTraceExpansion.value.
