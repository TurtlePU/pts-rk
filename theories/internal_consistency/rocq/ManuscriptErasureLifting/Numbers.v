(** A literal Natural row gives its value-dependent code envelope, even
    when its original carrier has only enough room for that one row. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticNumericEnvelopes ArithmeticNaturalTotality ArithmeticNaturalCodeEnvelope
 ArithmeticOriginalModelExistence ArithmeticModelCarrier ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticNumericFiniteModel.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition envelope G W R c i (raw:derives G(model W R(Succ W)))(row:derives G(fact R(Succ W)Natural[c;i])):
 derives G(ArithmeticPairEnvelope.envelope(ArithmeticNumericEnvelopes.ambient i)c).
Proof.
 pose(B:=Add W(ArithmeticNumericEnvelopes.head_limit i)).
 pose(inc:=ArithmeticAdditionCancellation.extend_right G W(ArithmeticNumericEnvelopes.head_limit i)).
 pose(fee:=ArithmeticDigitBounds.extend_left G W(ArithmeticNumericEnvelopes.head_limit i)).
 eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G B(Succ B))|].
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
 pose(dst:=and_right _ _ _(here J A))end.
 unfold shift_formula;rewrite ArithmeticCallEnvelope.envelope_rename,ArithmeticNaturalTotality.ambient_rename.
 pose proof(m _ raw)as M;rewrite model_rename in M.
 pose proof(m _ row)as H;rewrite fact_rename in H.
 apply(ArithmeticNaturalCodeEnvelope.at_value _ (shift_term B)(Var 0) _ _ dst).
 - pose proof(m _ fee)as f;cbn [rename_formula]in f;rewrite ArithmeticNumericEnvelopes.head_limit_rename in f;exact f.
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ inc)M dst H).
Qed.
Definition value G W R c i (raw:derives G(model W R(Succ W)))(row:derives G(fact R(Succ W)Natural[c;i])):derives G(Le i c):=
 ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ raw (and_left _ _ _ row)(and_right _ _ _ row).
Print Assumptions envelope.
