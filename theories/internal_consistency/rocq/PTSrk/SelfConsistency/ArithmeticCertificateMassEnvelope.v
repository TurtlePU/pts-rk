(** Internal elementary envelopes for opaque and paired mass constructors.
    Reuse the original pairing and base-two exponential deductions. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticExponentLaws ArithmeticExponentialSlack ArithmeticNumericEnvelopes ArithmeticNumericSlack
 ArithmeticQuoteEnvelopes ArithmeticTreeCodes.
Module ArithmeticCertificateMassEnvelope.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticTreeCodes.ArithmeticTreeCodes.

Definition holds s c:=envelope (ArithmeticQuoteEnvelopes.base s) c.
Lemma holds_bounded s c : bounded (holds s c).
Proof. constructor. Qed.
Lemma holds_rename s c f : rename_formula f (holds s c)=holds (rename_term f s) (rename_term f c).
Proof. unfold holds;rewrite envelope_rename,ArithmeticQuoteEnvelopes.base_rename;reflexivity. Qed.
Lemma holds_subst s c f : subst_formula f (holds s c)=holds (subst_term f s) (subst_term f c).
Proof. reflexivity. Qed.
Definition monotone G s t c (HS:derives G (Le s t)) (HC:derives G (holds s c)) : derives G (holds t c).
Proof.
 eapply enlarge;[|exact HC].
 apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone;exact HS.
Defined.
Definition opaque G c : derives G (holds (Succ c) c).
Proof.
 eapply (enlarge _ (ArithmeticNumericEnvelopes.ambient c)).
 - eapply transitive;[apply ArithmeticNumericSlack.ambient_monotone,successor_right,reflexive|].
   apply forget_successor,ArithmeticExponentLaws.lower.
 - apply ArithmeticNumericEnvelopes.value_envelope.
Defined.
Definition pair G x y a b (HX:derives G (holds a x)) (HY:derives G (holds b y)) :
 derives G (holds (Succ (Add a b)) (pair_term x y)).
Proof.
 eapply (enlarge _ (next (ArithmeticQuoteEnvelopes.base (Add a b)))).
 - eapply transitive;[apply ArithmeticExponentialSlack.next_exponential|].
   apply ArithmeticExponentLaws.monotone.
   apply forget_successor,forget_successor,ArithmeticNumericSlack.ambient_four_gap,reflexive.
 - apply pair_envelope.
   + eapply enlarge;[|exact HX].
     apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone,extend_right.
   + eapply enlarge;[|exact HY].
     apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone,extend_left.
Defined.
Definition equal G s t c d (HS:derives G (Eq s t)) (HC:derives G (Eq c d))
 (HH:derives G (holds s c)) : derives G (holds t d).
Proof.
 pose proof (eq_subst G s t (holds (Var 0) (shift_term c))) as H0.
 unfold inst in H0;rewrite !holds_subst in H0;cbn [subst_term replace_zero] in H0;rewrite !instantiate_shift_term in H0.
 pose proof (H0 HS HH) as K.
 pose proof (eq_subst G c d (holds (shift_term t) (Var 0))) as H1.
 unfold inst in H1;rewrite !holds_subst in H1;cbn [subst_term replace_zero] in H1;rewrite !instantiate_shift_term in H1.
 exact (H1 HC K).
Defined.
End ArithmeticCertificateMassEnvelope.
