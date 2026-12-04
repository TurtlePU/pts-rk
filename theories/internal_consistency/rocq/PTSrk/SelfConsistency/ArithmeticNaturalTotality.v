(** Actual EA existence of original Natural codes, under an explicit carrier
    capacity. The positive case uses proved bounded Positive existence. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
  ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticTreeCodes ArithmeticCallSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes
  ArithmeticNumericConstructors ArithmeticPositiveTotalitySyntax ArithmeticPositiveTotality.
Module ArithmeticNaturalTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.
Definition certificate W T n:=BEx (Exp (ambient n))
  (And (envelope (ambient (shift_term n)) (Var 0))
    (fact (shift_term T) (Succ (shift_term W)) Natural [Var 0;shift_term n])).
Lemma ambient_rename n f : rename_term f (ambient n)=ambient (rename_term f n).
Proof. unfold ambient;rewrite exponent_rename;reflexivity. Qed.
Lemma ambient_subst n s : subst_term s (ambient n)=ambient (subst_term s n).
Proof. unfold ambient;rewrite exponent_subst;reflexivity. Qed.
Lemma envelope_subst e a s : subst_formula s (envelope e a)=envelope (subst_term s e) (subst_term s a).
Proof. unfold envelope;cbn [subst_formula subst_term];rewrite numeral_subst;reflexivity. Qed.
Lemma certificate_bounded W T n : bounded (certificate W T n).
Proof. apply bounded_ex,bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma certificate_rename W T n f : rename_formula f (certificate W T n)=
  certificate (rename_term f W) (rename_term f T) (rename_term f n).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite ?ambient_rename,?envelope_rename,?fact_rename,?rename_shift;
  cbn [map rename_term lift_rename];rewrite ?ambient_rename,?rename_shift;reflexivity. Qed.
Lemma certificate_subst W T n s : subst_formula s (certificate W T n)=
  certificate (subst_term s W) (subst_term s T) (subst_term s n).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite ?ambient_subst,?envelope_subst,?fact_subst,?lift_shift;
  cbn [map subst_term lift_subst];rewrite ?ambient_subst,?lift_shift;reflexivity. Qed.
Lemma certificate_inst W T n : inst n (certificate (shift_term W) (shift_term T) (Var 0))=certificate W T n.
Proof. unfold inst;rewrite certificate_subst,!instantiate_shift_term;reflexivity. Qed.
Definition certificate_equal G W T n m (E:derives G (Eq n m)) (H:derives G (certificate W T n)) :
  derives G (certificate W T m).
Proof. pose proof (eq_subst G n m (certificate (shift_term W) (shift_term T) (Var 0))) as K;
  rewrite !certificate_inst in K;exact (K E H). Defined.
Definition introduce G W T n a (HB:derives G (envelope (ambient n) a))
  (HF:derives G (fact T (Succ W) Natural [a;n])) : derives G (certificate W T n).
Proof.
  apply (ex_intro _ _ a).
  cbn [inst subst_formula subst_term replace_zero];rewrite envelope_subst,fact_subst;
    cbn [map subst_term replace_zero];rewrite !ambient_subst,!instantiate_shift_term.
  apply and_intro;[|apply and_intro;assumption].
  eapply transitive;[apply extend_right|exact HB].
Defined.
Definition zero G W T (HL:derives G (model W T (Succ W)))
  (HW:derives G (Le (head_limit Zero) W)) : derives G (certificate W T Zero).
Proof.
  assert (HB:derives G (envelope (ambient Zero) Zero)) by
    (exact (small_literal G (ambient Zero) 0 ltac:(lia) (ambient_small G Zero))).
  eapply introduce;[exact HB|apply ArithmeticNumericConstructors.zero;[exact HL|]].
  eapply transitive;[apply head_bound;exact HB|exact HW].
Defined.
Definition from_positive G W T n (HL:derives G (model W T (Succ W)))
  (HP:derives G (ArithmeticPositiveTotalitySyntax.certificate W T n))
  (HW:derives G (Le (head_limit n) W)) : derives G (certificate W T n).
Proof.
  pose proof (renaming _ _ S HL) as HM;rewrite model_rename in HM;cbn [rename_term] in HM.
  pose proof (renaming _ _ S HW) as Hcapacity;cbn [rename_formula] in Hcapacity;rewrite head_limit_rename in Hcapacity.
  eapply ex_elim;[exact HP|].
  unfold shift_formula;rewrite certificate_rename.
  match goal with |-derives ?C _ =>assert (HB:derives C (envelope (ambient (shift_term n)) (Var 0))) by
    (apply code_enlarge;eapply and_left;eapply and_right;apply here) end.
  eapply introduce;[exact HB|apply ArithmeticNumericConstructors.from_positive;[apply under;exact HM| |]].
  - eapply and_right;eapply and_right;apply here.
  - eapply transitive;[apply head_bound;exact HB|apply under;exact Hcapacity].
Defined.
Definition natural_total G W T n (HL:derives G (model W T (Succ W)))
  (HW:derives G (Le (head_limit n) W)) : derives G (certificate W T n).
Proof.
  eapply or_elim;[apply (discrete G Zero n),ArithmeticOrderDeductions.zero| |].
  - eapply certificate_equal;[apply here|apply zero;[apply under;exact HL|]].
    eapply transitive;[apply head_monotone,ArithmeticOrderDeductions.zero|apply under;exact HW].
  - eapply from_positive;[apply under;exact HL| |apply under;exact HW].
    apply ArithmeticPositiveTotality.positive_total;[apply under;exact HL|apply here|apply under;exact HW].
Defined.
End ArithmeticNaturalTotality.
Print Assumptions ArithmeticNaturalTotality.certificate_equal.
Print Assumptions ArithmeticNaturalTotality.natural_total.
