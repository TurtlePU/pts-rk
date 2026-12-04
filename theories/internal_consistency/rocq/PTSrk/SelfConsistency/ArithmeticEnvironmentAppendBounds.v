(** A fixed elementary append envelope in the original list codes, with original output-scope query bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallBounds ArithmeticExponentLaws ArithmeticCheckerProgram ArithmeticShiftEnvelopes ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram ArithmeticEnvironmentAppendSetup ArithmeticContextInsertionBounds ArithmeticHereditaryProgram.
Module ArithmeticEnvironmentAppendBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCallBounds.ArithmeticCallBounds ArithmeticExponentLaws.ArithmeticExponentLaws ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram.ArithmeticOffsetEnvironmentProgram.
Import ArithmeticEnvironmentAppendSetup.ArithmeticEnvironmentAppendSetup.
Definition source_field G W x (HX:derives G (Le x W)) : derives G (Le x (seed W)).
Proof. eapply transitive;[exact HX|apply extend_right]. Defined.
Definition length_field G W l k (HL:derives G (Le l W)) (HK:derives G (Le k W)) : derives G (Le (Add l k) (seed W)).
Proof. exact (ArithmeticAdditionOrder.monotone G _ _ _ _ HL HK). Defined.
Definition input_envelope G W x (HX:derives G (Le x (seed W))) : derives G (envelope (exponent W (seed W)) x).
Proof. apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact HX|apply extend_left]. Defined.
Definition output_envelope G W I F (HI:derives G (Le I (seed W))) (HF:derives G (envelope (exponent W I) F)) : derives G (envelope (exponent W (seed W)) F).
Proof. eapply enlarge;[apply ArithmeticShiftEnvelopes.monotone;[apply reflexive|exact HI]|exact HF]. Defined.
Definition append_head G W E I F (HE:derives G (Le E W)) (HI:derives G (Le I W))
 (HF:derives G (envelope (exponent W I) F)) : derives G (Le (append_query E I F) (limit W)).
Proof.
 eapply transitive.
 - eapply ArithmeticCallEnvelope.call_bound;[apply ArithmeticShiftEnvelopes.small|].
   split;[apply input_envelope,source_field;exact HE|split;[apply input_envelope,source_field;exact HI|split;[eapply output_envelope;[apply source_field;exact HI|exact HF]|exact tt]]].
 - apply ArithmeticExponentLaws.monotone;apply (level_increases 1 _ (level 4 (exponent W (seed W)))).
Defined.
Definition scope_head G W I n l k F (HI:derives G (Le I W)) (HN:derives G (Le n W))
 (HL:derives G (Le l W)) (HK:derives G (Le k W)) (HF:derives G (envelope (exponent W I) F)) :
 derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;Add l k;F]) (limit W)).
Proof.
 eapply transitive.
 - eapply ArithmeticCallEnvelope.call_bound;[apply ArithmeticShiftEnvelopes.small|].
   split;[apply input_envelope,source_field;exact HN|split;[apply input_envelope;exact (length_field G W l k HL HK)|split;[eapply output_envelope;[apply source_field;exact HI|exact HF]|exact tt]]].
 - apply ArithmeticExponentLaws.monotone;apply (level_increases 1 _ (level 4 (exponent W (seed W)))).
Defined.
Definition base_envelope G W E (HE:derives G (Le E W)) : derives G (envelope (exponent W (atom GEmpty)) E).
Proof. apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[apply source_field;exact HE|].
 eapply transitive;[apply successor_right,reflexive|apply extend_right]. Defined.
Definition extension_envelope G W I a F (HF:derives G (envelope (exponent W I) F)) :
 derives G (envelope (exponent W (binary GExtend I a)) (binary GExtend F a)).
Proof. exact (ArithmeticContextInsertionBounds.lifted G (seed W) Zero I a F a (zero G _) HF (ArithmeticShiftEnvelopes.input_envelope G Zero a a (extend_left G Zero a))). Defined.
End ArithmeticEnvironmentAppendBounds.
Print Assumptions ArithmeticEnvironmentAppendBounds.append_head.
Print Assumptions ArithmeticEnvironmentAppendBounds.scope_head.
Print Assumptions ArithmeticEnvironmentAppendBounds.extension_envelope.
