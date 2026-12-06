(** Fixed original-input envelopes for shifting finite environments. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallBounds ArithmeticExponentLaws ArithmeticCheckerProgram
  ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticHereditaryProgram.
Module ArithmeticEnvironmentShiftBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition seed B W:=Succ (Add B W).
Definition exponent B W E:=ArithmeticContextInsertionBounds.exponent (seed B W) E.
Definition limit B W:=ArithmeticContextInsertionBounds.limit (seed B W).
Lemma seed_rename B W f : rename_term f (seed B W)=seed (rename_term f B) (rename_term f W).
Proof. reflexivity. Qed.
Lemma seed_subst B W s : subst_term s (seed B W)=seed (subst_term s B) (subst_term s W).
Proof. reflexivity. Qed.
Lemma exponent_rename B W E f : rename_term f (exponent B W E)=
  exponent (rename_term f B) (rename_term f W) (rename_term f E).
Proof. unfold exponent;rewrite ArithmeticContextInsertionBounds.exponent_rename;reflexivity. Qed.
Lemma exponent_subst B W E s : subst_term s (exponent B W E)=
  exponent (subst_term s B) (subst_term s W) (subst_term s E).
Proof. unfold exponent;rewrite ArithmeticContextInsertionBounds.exponent_subst;reflexivity. Qed.
Lemma limit_rename B W f : rename_term f (limit B W)=limit (rename_term f B) (rename_term f W).
Proof. unfold limit;rewrite ArithmeticContextInsertionBounds.limit_rename;reflexivity. Qed.
Lemma limit_subst B W s : subst_term s (limit B W)=limit (subst_term s B) (subst_term s W).
Proof. unfold limit;rewrite ArithmeticContextInsertionBounds.limit_subst;reflexivity. Qed.
Definition source_field G B W x (HX:derives G (Le x W)) : derives G (Le x (seed B W)).
Proof. unfold seed;apply successor_right;eapply transitive;[exact HX|apply extend_left]. Defined.
Definition source_successor G B W x (HX:derives G (Le x W)) : derives G (Le (Succ x) (seed B W)).
Proof. unfold seed;apply successor_monotone;eapply transitive;[exact HX|apply extend_left]. Defined.
Definition original_field G B W x (HX:derives G (Le x B)) : derives G (Le x (seed B W)).
Proof. unfold seed;apply successor_right;eapply transitive;[exact HX|apply extend_right]. Defined.
Definition input_envelope G B W x (HX:derives G (Le x (seed B W))) :
  derives G (envelope (exponent B W (seed B W)) x).
Proof. apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact HX|apply extend_left]. Defined.
Definition output_envelope G B W E F (HE:derives G (Le E (seed B W)))
  (HF:derives G (envelope (exponent B W E) F)) : derives G (envelope (exponent B W (seed B W)) F).
Proof. eapply enlarge;[apply ArithmeticShiftEnvelopes.monotone;[apply reflexive|exact HE]|exact HF]. Defined.
Definition shift_head G B W E F (HE:derives G (Le E (seed B W)))
  (HF:derives G (envelope (exponent B W E) F)) : derives G (Le (query EnvShift [E;F]) (limit B W)).
Proof.
  eapply transitive.
  - eapply ArithmeticCallEnvelope.call_bound;[apply ArithmeticShiftEnvelopes.small|].
    split;[apply input_envelope;exact HE|split;[exact (output_envelope G B W E F HE HF)|exact tt]].
  - apply ArithmeticExponentLaws.monotone;apply (level_increases 2 _ (level 3 (exponent B W (seed B W)))).
Defined.
Definition scope_head G B W E n k F (HE:derives G (Le E (seed B W)))
  (HN:derives G (Le n (seed B W))) (HK:derives G (Le k (seed B W)))
  (HF:derives G (envelope (exponent B W E) F)) : derives G (Le (query EnvScope [n;k;F]) (limit B W)).
Proof.
  eapply transitive.
  - eapply ArithmeticCallEnvelope.call_bound;[apply ArithmeticShiftEnvelopes.small|].
    split;[apply input_envelope;exact HN|split;[apply input_envelope;exact HK|split;[exact (output_envelope G B W E F HE HF)|exact tt]]].
  - apply ArithmeticExponentLaws.monotone;apply (level_increases 1 _ (level 4 (exponent B W (seed B W)))).
Defined.
Definition empty_envelope G B W : derives G (envelope (exponent B W (atom GEmpty)) (atom GEmpty)).
Proof. apply ArithmeticShiftEnvelopes.input_envelope,extend_left. Defined.
Definition extended_envelope G B W n E a F u (HN:derives G (Le n (seed B W)))
  (HE:derives G (envelope (exponent B W E) F))
  (HA:derives G (envelope (ArithmeticShiftEnvelopes.exponent n a) u)) :
  derives G (envelope (exponent B W (binary GExtend E a)) (binary GExtend F u)).
Proof. exact (ArithmeticContextInsertionBounds.lifted G (seed B W) n E a F u HN HE HA). Defined.
End ArithmeticEnvironmentShiftBounds.
Print Assumptions ArithmeticEnvironmentShiftBounds.shift_head.
Print Assumptions ArithmeticEnvironmentShiftBounds.scope_head.
Print Assumptions ArithmeticEnvironmentShiftBounds.extended_envelope.
