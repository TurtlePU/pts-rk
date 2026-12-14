(** An elementary carrier for consecutive-variable lists. The envelope grows
    with list LENGTH, not with the preceding list CODE. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
  ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticExponentLaws
  ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentialSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes
  ArithmeticHereditaryProgram ArithmeticVariableEnvironmentProgram.
Module ArithmeticVariableListBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition exponent N k:=ArithmeticShiftEnvelopes.exponent (Succ N) k.
Definition limit N:=Exp (level 6 (exponent N N)).
Lemma exponent_rename N k f : rename_term f (exponent N k)=exponent (rename_term f N) (rename_term f k).
Proof. unfold exponent;rewrite ArithmeticShiftEnvelopes.exponent_rename;reflexivity. Qed.
Lemma exponent_subst N k s : subst_term s (exponent N k)=exponent (subst_term s N) (subst_term s k).
Proof. unfold exponent;rewrite ArithmeticShiftEnvelopes.exponent_subst;reflexivity. Qed.
Lemma limit_rename N f : rename_term f (limit N)=limit (rename_term f N).
Proof. unfold limit;cbn [rename_term];rewrite level_rename,exponent_rename;reflexivity. Qed.
Lemma limit_subst N s : subst_term s (limit N)=limit (subst_term s N).
Proof. unfold limit;cbn [subst_term];rewrite level_subst,exponent_subst;reflexivity. Qed.
Definition small G N k : derives G (Le (numeral 5) (exponent N k)).
Proof. apply ArithmeticShiftEnvelopes.small. Defined.
Definition monotone G N k l (HK:derives G (Le k l)) : derives G (Le (exponent N k) (exponent N l)).
Proof. apply ArithmeticShiftEnvelopes.monotone;[apply reflexive|exact HK]. Defined.
Definition field_envelope G N k x (HX:derives G (Le x N)) : derives G (envelope (exponent N k) x).
Proof. apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[apply successor_right;exact HX|apply extend_right]. Defined.
Definition literal_envelope G N k a (HA:a<=32) : derives G (envelope (exponent N k) (numeral a)).
Proof.
  eapply (enlarge _ (numeral 6)).
  - eapply transitive;[apply successor_monotone,ArithmeticNumericEnvelopes.ambient_small|apply ArithmeticExponentLaws.lower].
  - unfold envelope;eapply left_equality;[apply symmetry,ArithmeticNumeralDeductions.add|].
    eapply right_equality;[apply symmetry;exact (ArithmeticNumeralExponent.power 6 G)|].
    apply ArithmeticNumeralDeductions.order;change (a+16<=64);lia.
Defined.
Definition empty_envelope G N : derives G (envelope (exponent N Zero) (atom GEmpty)).
Proof. apply literal_envelope;cbn;lia. Defined.
Definition variable_envelope G N k i a (HI:derives G (Le i N))
  (HA:derives G (envelope (ArithmeticNumericEnvelopes.ambient i) a)) :
  derives G (envelope (exponent N k) (unary TVar a)).
Proof.
  eapply enlarge.
  - eapply transitive;[apply ArithmeticExponentialSlack.next_numeric|].
    apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_strict.
    eapply transitive;[apply successor_monotone;exact HI|apply extend_right].
  - apply pair_envelope;[apply small_literal;[cbn;lia|apply ArithmeticNumericEnvelopes.ambient_small]|exact HA].
Defined.
Definition extension_envelope G N k E a
  (HE:derives G (envelope (exponent N k) E))
  (HA:derives G (envelope (exponent N k) (unary TVar a))) :
  derives G (envelope (exponent N (Succ k)) (binary GExtend E (unary TVar a))).
Proof.
  eapply enlarge.
  - eapply transitive;[apply ArithmeticExponentialSlack.binary_exponential|].
    apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_four_gap.
    eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|apply reflexive].
  - apply pair_envelope;[eapply enlarge;[apply next_increases|apply literal_envelope;cbn;lia]|apply pair_envelope;assumption].
Defined.
Definition output_envelope G N k E (HK:derives G (Le k N))
  (HE:derives G (envelope (exponent N k) E)) : derives G (envelope (exponent N N) E).
Proof. eapply enlarge;[apply monotone;exact HK|exact HE]. Defined.
Definition code_bound G N k E (HK:derives G (Le k N))
  (HE:derives G (envelope (exponent N k) E)) : derives G (Le E (limit N)).
Proof.
  eapply transitive;[eapply transitive;[apply extend_right|exact (output_envelope G N k E HK HE)]|].
  apply ArithmeticExponentLaws.monotone,level_increases.
Defined.
Definition scope_head G N k E (HK:derives G (Le k N))
  (HE:derives G (envelope (exponent N k) E)) :
  derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [N;k;E]) (limit N)).
Proof.
  eapply transitive;[apply (call_bound G (exponent N N));[apply small|]|].
  - split;[apply field_envelope,reflexive|split;[apply field_envelope;exact HK|split;[exact (output_envelope G N k E HK HE)|exact tt]]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 2 G (level 4 (exponent N N))).
Defined.
Definition variables_head G N i k E (HI:derives G (Le i N)) (HK:derives G (Le k N))
  (HE:derives G (envelope (exponent N k) E)) :
  derives G (Le (ArithmeticVariableEnvironmentProgram.query i E) (limit N)).
Proof.
  eapply transitive;[apply (call_bound G (exponent N N));[apply small|]|].
  - split;[apply field_envelope;exact HI|split;[exact (output_envelope G N k E HK HE)|exact tt]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 3 G (level 3 (exponent N N))).
Defined.
Definition numeric_capacity G N i (HI:derives G (Le i N)) :
  derives G (Le (ArithmeticNumericEnvelopes.head_limit i) (limit N)).
Proof.
  apply ArithmeticExponentLaws.monotone.
  eapply transitive;[apply level_monotone|exact (level_increases 3 G (level 3 (exponent N N)))].
  eapply transitive;[apply ArithmeticNumericSlack.ambient_monotone|apply forget_successor,ArithmeticExponentLaws.lower].
  eapply transitive;[apply successor_right;exact HI|apply extend_right].
Defined.
Definition variable_scope_head G N i a (HI:derives G (Le i N))
  (HA:derives G (envelope (ArithmeticNumericEnvelopes.ambient i) a)) :
  derives G (Le (invoke Scope [N;unary TVar a]) (limit N)).
Proof.
  eapply transitive;[apply (call_bound G (exponent N N));[apply small|]|].
  - split;[apply field_envelope,reflexive|split;[exact (variable_envelope G N N i a HI HA)|exact tt]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 3 G (level 3 (exponent N N))).
Defined.
End ArithmeticVariableListBounds.
Print Assumptions ArithmeticVariableListBounds.extension_envelope.
Print Assumptions ArithmeticVariableListBounds.numeric_capacity.
Print Assumptions ArithmeticVariableListBounds.scope_head.
