(** One source-dependent envelope for all bounded pointwise offsets. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallBounds ArithmeticExponentLaws ArithmeticCheckerProgram ArithmeticShiftEnvelopes ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram.
Module ArithmeticOffsetEnvironmentBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCallBounds.ArithmeticCallBounds ArithmeticExponentLaws.ArithmeticExponentLaws ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram.ArithmeticOffsetEnvironmentProgram.
Definition seed B W:=ArithmeticEnvironmentShiftBounds.seed (Add B B) W.
Definition exponent B W E:=ArithmeticEnvironmentShiftBounds.exponent (Add B B) W E.
Definition limit B W:=ArithmeticEnvironmentShiftBounds.limit (Add B B) W.
Lemma seed_rename B W f : rename_term f (seed B W)=seed (rename_term f B) (rename_term f W).
Proof. reflexivity. Qed.
Lemma seed_subst B W f : subst_term f (seed B W)=seed (subst_term f B) (subst_term f W).
Proof. reflexivity. Qed.
Lemma exponent_rename B W E f : rename_term f (exponent B W E)=exponent (rename_term f B) (rename_term f W) (rename_term f E).
Proof. unfold exponent;rewrite ArithmeticEnvironmentShiftBounds.exponent_rename;reflexivity. Qed.
Lemma exponent_subst B W E f : subst_term f (exponent B W E)=exponent (subst_term f B) (subst_term f W) (subst_term f E).
Proof. unfold exponent;rewrite ArithmeticEnvironmentShiftBounds.exponent_subst;reflexivity. Qed.
Lemma limit_rename B W f : rename_term f (limit B W)=limit (rename_term f B) (rename_term f W).
Proof. unfold limit;rewrite ArithmeticEnvironmentShiftBounds.limit_rename;reflexivity. Qed.
Lemma limit_subst B W f : subst_term f (limit B W)=limit (subst_term f B) (subst_term f W).
Proof. unfold limit;rewrite ArithmeticEnvironmentShiftBounds.limit_subst;reflexivity. Qed.
Definition source_field G B W x (H:derives G (Le x W)) : derives G (Le x (seed B W)).
Proof. apply ArithmeticEnvironmentShiftBounds.source_field;exact H. Defined.
Definition offset_field G B W d (H:derives G (Le d B)) : derives G (Le d (seed B W)).
Proof. apply ArithmeticEnvironmentShiftBounds.original_field;eapply transitive;[exact H|apply extend_right]. Defined.
Definition length_field G B W n d (HN:derives G (Le n W)) (HD:derives G (Le d B)) : derives G (Le (Add n d) (seed B W)).
Proof.
 unfold seed,ArithmeticEnvironmentShiftBounds.seed;apply successor_right.
 eapply left_equality;[apply commutative|].
 apply ArithmeticAdditionOrder.monotone;[eapply transitive;[exact HD|apply extend_right]|exact HN].
Defined.
Definition map_head G B W d E F (HD:derives G (Le d (seed B W))) (HE:derives G (Le E (seed B W)))
 (HF:derives G (envelope (exponent B W E) F)) : derives G (Le (query d E F) (limit B W)).
Proof.
 eapply transitive.
 - eapply ArithmeticCallEnvelope.call_bound;[apply ArithmeticShiftEnvelopes.small|].
   split;[apply ArithmeticEnvironmentShiftBounds.input_envelope;exact HD|].
   split;[apply ArithmeticEnvironmentShiftBounds.input_envelope;exact HE|].
   split;[exact (ArithmeticEnvironmentShiftBounds.output_envelope G (Add B B) W E F HE HF)|exact tt].
 - apply ArithmeticExponentLaws.monotone;apply (level_increases 1 _ (level 4 (exponent B W (seed B W)))).
Defined.
End ArithmeticOffsetEnvironmentBounds.
Print Assumptions ArithmeticOffsetEnvironmentBounds.length_field.
Print Assumptions ArithmeticOffsetEnvironmentBounds.map_head.
