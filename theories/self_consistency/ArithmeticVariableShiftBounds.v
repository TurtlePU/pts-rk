(** Literal natural codes and shifts of consecutive entries fit the same
    length-based elementary carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticCallBounds ArithmeticExponentLaws
  ArithmeticNaturalTotality ArithmeticNaturalInjectivity ArithmeticShiftConstructors ArithmeticHereditaryProgram ArithmeticVariableListBounds.
Module ArithmeticVariableShiftBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticVariableListBounds.ArithmeticVariableListBounds.
Definition natural_envelope G N W R i a (MR:derives G (model W R (Succ W)))
  (HC:derives G (Le (limit N) W)) (HI:derives G (Le i N))
  (HN:derives G (fact R (Succ W) Natural [a;i])) :
  derives G (envelope (ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.ambient i) a).
Proof.
  assert (BC:derives G (Le (ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.head_limit i) W)) by
    (eapply transitive;[apply numeric_capacity;exact HI|exact HC]).
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S HN) as PN;rewrite fact_rename in PN;cbn [map] in PN.
  eapply ex_elim;[exact (ArithmeticNaturalTotality.natural_total G W R i MR BC)|].
  unfold shift_formula;rewrite envelope_rename,ArithmeticNaturalTotality.ambient_rename.
  eapply left_equality;[apply addition_left|eapply and_left;eapply and_right;apply here].
  eapply ArithmeticNaturalInjectivity.natural_injective;[relax PR|eapply and_right;eapply and_right;apply here|relax PN].
Defined.
Definition variable_shift_head G N k a b
  (HA:derives G (envelope (exponent N k) (unary TVar a)))
  (HB:derives G (envelope (exponent N k) (unary TVar b))) (HK:derives G (Le k N)) :
  derives G (Le (invoke Shift [Zero;unary TVar a;unary TVar b]) (limit N)).
Proof.
  eapply transitive;[apply (call_bound G (exponent N N));[apply small|]|].
  - split;[apply field_envelope,zero|split;[exact (output_envelope G N k _ HK HA)|split;[exact (output_envelope G N k _ HK HB)|exact tt]]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 2 G (level 4 (exponent N N))).
Defined.
Definition shift_entry G N W R i a b (MR:derives G (model W R (Succ W)))
  (HC:derives G (Le (limit N) W)) (HI:derives G (Le (Succ i) N))
  (HA:derives G (fact R (Succ W) Natural [a;i]))
  (HB:derives G (fact R (Succ W) Natural [b;Succ i])) :
  derives G (fact R (Succ W) Shift [Zero;unary TVar a;unary TVar b]).
Proof.
  eapply ArithmeticShiftConstructors.above;[exact MR|exact HA|exact HB|apply zero|].
  eapply transitive;[apply (variable_shift_head G N Zero)|exact HC].
  - apply (variable_envelope G N Zero i a);[apply forget_successor;exact HI|eapply natural_envelope;[exact MR|exact HC|apply forget_successor;exact HI|exact HA]].
  - apply (variable_envelope G N Zero (Succ i) b);[exact HI|eapply natural_envelope;[exact MR|exact HC|exact HI|exact HB]].
  - apply zero.
Defined.
Definition shift_head G N k E F (HK:derives G (Le k N))
  (HE:derives G (envelope (exponent N k) E)) (HF:derives G (envelope (exponent N k) F)) :
  derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [E;F]) (limit N)).
Proof.
  eapply transitive;[apply (call_bound G (exponent N N));[apply small|]|].
  - split;[exact (output_envelope G N k E HK HE)|split;[exact (output_envelope G N k F HK HF)|exact tt]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 3 G (level 3 (exponent N N))).
Defined.
Definition identity_head G N k E (HK:derives G (Le k N))
  (HE:derives G (envelope (exponent N k) E)) :
  derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Identity [k;E]) (limit N)).
Proof.
  eapply transitive;[apply (call_bound G (exponent N N));[apply small|]|].
  - split;[apply field_envelope;exact HK|split;[exact (output_envelope G N k E HK HE)|exact tt]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 3 G (level 3 (exponent N N))).
Defined.
End ArithmeticVariableShiftBounds.
Print Assumptions ArithmeticVariableShiftBounds.natural_envelope.
Print Assumptions ArithmeticVariableShiftBounds.shift_entry.
Print Assumptions ArithmeticVariableShiftBounds.identity_head.
