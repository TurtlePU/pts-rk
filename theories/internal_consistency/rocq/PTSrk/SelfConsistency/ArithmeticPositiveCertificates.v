(** Introduce bounded original numeral certificates from actual closure laws. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPositiveCases ArithmeticNumericConstructors
  ArithmeticNumericEnvelopes ArithmeticPositiveTotalitySyntax.
Module ArithmeticPositiveCertificates.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPositiveCases.ArithmeticPositiveCases
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticPositiveTotalitySyntax.ArithmeticPositiveTotalitySyntax.
Lemma value_rename odd n f : rename_term f (value odd n)=value odd (rename_term f n).
Proof. destruct odd;reflexivity. Qed.
Lemma certificate_inst W T n : inst n (certificate (shift_term W) (shift_term T) (Var 0))=certificate W T n.
Proof. unfold inst;rewrite certificate_subst,!instantiate_shift_term;reflexivity. Qed.
Definition certificate_equal G W T n m (E:derives G (Eq n m)) (H:derives G (certificate W T n)) :
  derives G (certificate W T m).
Proof. pose proof (eq_subst G n m (certificate (shift_term W) (shift_term T) (Var 0))) as K;
  rewrite !certificate_inst in K;exact (K E H). Defined.
Definition one G W T (HL:derives G (model W T (Succ W)))
  (HW:derives G (Le (head_limit (Succ Zero)) W)) : derives G (certificate W T (Succ Zero)).
Proof. eapply introduce;[apply one_bound|apply ArithmeticNumericConstructors.one;[exact HL|]].
  eapply transitive;[apply positive_head_bound,one_bound|exact HW]. Defined.
Definition digit_point G odd W T q a (HL:derives G (model W T (Succ W)))
  (HB:derives G (code_bound q a)) (HF:derives G (fact T (Succ W) Positive [a;q]))
  (HW:derives G (Le (head_limit (value odd q)) W)) : derives G (certificate W T (value odd q)).
Proof. eapply introduce;[apply digit_bound;exact HB|apply ArithmeticNumericConstructors.digit;[exact HL|exact HF|]].
  eapply transitive;[apply positive_head_bound,digit_bound;exact HB|exact HW]. Defined.
Definition digit G odd W T q (HL:derives G (model W T (Succ W)))
  (HC:derives G (certificate W T q)) (HW:derives G (Le (head_limit (value odd q)) W)) :
  derives G (certificate W T (value odd q)).
Proof.
  pose proof (renaming _ _ S HL) as HM;rewrite model_rename in HM;cbn [rename_term] in HM.
  pose proof (renaming _ _ S HW) as HCapa;cbn [rename_formula] in HCapa;rewrite head_limit_rename,value_rename in HCapa.
  eapply ex_elim;[exact HC|].
  unfold shift_formula;rewrite certificate_rename,value_rename.
  eapply digit_point;[apply under;exact HM| | |apply under;exact HCapa].
  - eapply and_left;eapply and_right;apply here.
  - eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticPositiveCertificates.
Print Assumptions ArithmeticPositiveCertificates.certificate_equal.
Print Assumptions ArithmeticPositiveCertificates.one.
Print Assumptions ArithmeticPositiveCertificates.digit.
