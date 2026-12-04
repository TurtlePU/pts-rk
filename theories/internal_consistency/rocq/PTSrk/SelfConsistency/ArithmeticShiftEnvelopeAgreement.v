(** Every supplied original Shift output satisfies the constructed source
    envelope: compare it with the bounded witness by proved functionality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticShiftEnvelopes ArithmeticShiftOutputSyntax ArithmeticShiftTotality ArithmeticShiftFunctionality.
Module ArithmeticShiftEnvelopeAgreement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes.
Definition output_equal G e u v (HE:derives G (Eq u v)) (HU:derives G (envelope e u)) : derives G (envelope e v).
Proof. eapply left_equality;[apply addition_left;exact HE|exact HU]. Defined.
Definition output_bound G B R W T n k t u (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;t]))
  (HF:derives G (fact T (Succ W) Shift [k;t;u])) : derives G (envelope (exponent n t) u).
Proof.
  pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF.
  eapply ex_elim;[exact (ArithmeticShiftTotality.shift_total G B R W T n k t MS MT HC HK HS)|].
  unfold shift_formula;rewrite envelope_rename,exponent_rename.
  eapply output_equal.
  - eapply ArithmeticShiftFunctionality.shift_unique;[apply under;exact PT|
      eapply and_right;eapply and_right;apply here|apply under;exact PF].
  - eapply and_left;eapply and_right;apply here.
Defined.
Definition common_bound G B R W T n k t u (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;t]))
  (HF:derives G (fact T (Succ W) Shift [k;t;u])) : derives G (envelope (exponent B B) u).
Proof.
  eapply (enlarge _ (exponent n t)).
  - apply monotone;apply reflects;first [exact (field_bound G R (Succ B) Scope [n;t] 0 HS)|exact (field_bound G R (Succ B) Scope [n;t] 1 HS)].
  - exact (output_bound G B R W T n k t u MS MT HC HK HS HF).
Defined.
End ArithmeticShiftEnvelopeAgreement.
Print Assumptions ArithmeticShiftEnvelopeAgreement.output_bound.
Print Assumptions ArithmeticShiftEnvelopeAgreement.common_bound.
