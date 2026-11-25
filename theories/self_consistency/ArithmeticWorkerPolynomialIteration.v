(** One affine budget for repeated degree-64 worker-logarithm updates.
    The step count occurs in an elementary exponent, never as tower height. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticReplacementCodeBudget ArithmeticAffineIterationEnvelope ArithmeticPolynomialTermEnvelope ArithmeticBoundedWorkerDataEnvelope ArithmeticBoundedWorkerLogarithm ArithmeticBoundedWorkerLimits ArithmeticQuantifierBlocks ArithmeticBoundedWorkerLimitActions.
Module ArithmeticWorkerPolynomialIteration.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition rate:=ArithmeticPolynomialTermEnvelope.affine_rate (ArithmeticPolynomialTermEnvelope.depth (ArithmeticBoundedWorkerDataEnvelope.logarithm (Var 0))).
Definition budget b d:=ArithmeticAffineIterationEnvelope.value rate b d.
Definition initial G b L (HL:derives G (envelope b L)) : derives G (envelope (budget b Zero) L).
Proof. eapply enlarge;[apply ArithmeticAffineIterationEnvelope.initial|exact HL]. Defined.
Definition small G b d (HB:derives G (Le (numeral 5) b)) : derives G (Le (numeral 5) (budget b d)).
Proof. eapply transitive;[exact HB|apply ArithmeticReplacementCodeBudget.input_lower]. Defined.
Definition update G b L (HB:derives G (Le (numeral 5) b)) (HL:derives G (envelope b L)) :
 derives G (envelope (ArithmeticReplacementCodeBudget.gain rate b) (ArithmeticBoundedWorkerDataEnvelope.logarithm L)).
Proof.
 pose proof (ArithmeticPolynomialTermEnvelope.affine (ArithmeticBoundedWorkerDataEnvelope.logarithm (Var 0)) 64 G
 (fun _=>L) b ArithmeticBoundedWorkerLogarithm.logarithm_degree HB (fun _=>HL)) as H.
 rewrite ArithmeticBoundedWorkerDataEnvelope.logarithm_subst in H;exact H.
Defined.
Definition step G b d L (HB:derives G (Le (numeral 5) b)) (HL:derives G (envelope (budget b d) L)) :
 derives G (envelope (budget b (Succ d)) (ArithmeticBoundedWorkerDataEnvelope.logarithm L)).
Proof. eapply enlarge;[apply ArithmeticAffineIterationEnvelope.step|exact (update G (budget b d) L (small G b d HB) HL)]. Defined.
Definition monotone G b d j (HD:derives G (Le d j)) : derives G (Le (budget b d) (budget b j)).
Proof. apply ArithmeticAffineIterationEnvelope.monotone;exact HD. Defined.
Definition upper b d:=Exp (Add (Succ b) (Mul (Succ rate) d)).
Definition elementary G b d : derives G (Le (budget b d) (upper b d)).
Proof. apply ArithmeticAffineIterationEnvelope.elementary. Defined.
Definition logarithm_bound G b d L (HL:derives G (envelope (budget b d) L)) : derives G (Le L (Exp (upper b d))).
Proof. eapply transitive;[apply extend_right|].
 eapply transitive;[exact HL|apply ArithmeticExponentLaws.monotone,elementary]. Defined.
Definition data_bound G b d L C (HL:derives G (envelope (budget b d) L)) (HC:derives G (envelope L C)) :
 derives G (Le C (Exp (Exp (upper b d)))).
Proof. eapply transitive;[apply extend_right|].
 eapply transitive;[exact HC|apply ArithmeticExponentLaws.monotone;exact (logarithm_bound G b d L HL)]. Defined.
Definition polynomial_small G L : derives G (Le (numeral 5) (ArithmeticBoundedWorkerDataEnvelope.logarithm L)).
Proof. eapply transitive;[apply (extend_right G (numeral 5))|apply level_increases]. Defined.
Definition transport_data_bound G Q b d L
 (HB:derives G (Le (numeral 5) b)) (HL:derives G (Le (numeral 5) L))
 (HS:derives G (envelope (budget b d) L))
 (HC:derives G (envelope L (ArithmeticBoundedWorkerLimits.source_size Q))) :
 derives G (Le (ArithmeticBoundedWorkerLimits.data_worker Q L) (Exp (Exp (upper b (Succ d))))).
Proof.
 apply (data_bound G b (Succ d) (ArithmeticBoundedWorkerDataEnvelope.logarithm L));
 [exact (step G b d L HB HS)|exact (ArithmeticBoundedWorkerDataEnvelope.envelope_bound G Q L HL HC)].
Defined.
Definition step_sentence:=ArithmeticQuantifierBlocks.alls 3
 (Imp (Le (numeral 5) (Var 2)) (Imp (envelope (budget (Var 2) (Var 1)) (Var 0))
 (envelope (budget (Var 2) (Succ (Var 1))) (ArithmeticBoundedWorkerDataEnvelope.logarithm (Var 0))))).
Definition step_universal : derives [] step_sentence.
Proof. unfold step_sentence;repeat apply all_intro;do 2 apply imp_intro;apply step;[apply under,here|apply here]. Defined.
Definition bound_sentence:=ArithmeticQuantifierBlocks.alls 4
 (Imp (envelope (budget (Var 3) (Var 2)) (Var 1)) (Imp (envelope (Var 1) (Var 0))
 (Le (Var 0) (Exp (Exp (upper (Var 3) (Var 2))))))).
Definition bound_universal : derives [] bound_sentence.
Proof. unfold bound_sentence;repeat apply all_intro;do 2 apply imp_intro;apply (data_bound _ (Var 3) (Var 2) (Var 1));[apply under,here|apply here]. Defined.
End ArithmeticWorkerPolynomialIteration.
Print Assumptions ArithmeticWorkerPolynomialIteration.step.
Print Assumptions ArithmeticWorkerPolynomialIteration.data_bound.
Print Assumptions ArithmeticWorkerPolynomialIteration.step_universal.
Print Assumptions ArithmeticWorkerPolynomialIteration.bound_universal.

Print Assumptions ArithmeticWorkerPolynomialIteration.transport_data_bound.

Print Assumptions ArithmeticWorkerPolynomialIteration.update.
