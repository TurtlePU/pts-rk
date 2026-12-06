(** One affine budget for complete degree-64 joint-data updates.
    The step count occurs in an elementary exponent, never as tower height. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticReplacementCodeBudget ArithmeticAffineIterationEnvelope ArithmeticPolynomialTermEnvelope ArithmeticJointWorkerData ArithmeticBoundedWorkerLogarithm ArithmeticBoundedWorkerLimits ArithmeticWorkerPolynomialIteration ArithmeticQuantifierBlocks ArithmeticBoundedWorkerLimitActions.
Module ArithmeticJointWorkerIteration.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition rate:=ArithmeticPolynomialTermEnvelope.affine_rate (ArithmeticPolynomialTermEnvelope.depth (ArithmeticJointWorkerData.logarithm (Var 0))).
Definition budget b d:=ArithmeticAffineIterationEnvelope.value rate b d.
Definition initial G b L (HL:derives G (envelope b L)) : derives G (envelope (budget b Zero) L).
Proof. eapply enlarge;[apply ArithmeticAffineIterationEnvelope.initial|exact HL]. Defined.
Definition small G b d (HB:derives G (Le (numeral 5) b)) : derives G (Le (numeral 5) (budget b d)).
Proof. eapply transitive;[exact HB|apply ArithmeticReplacementCodeBudget.input_lower]. Defined.
Definition update G b L (HB:derives G (Le (numeral 5) b)) (HL:derives G (envelope b L)) :
 derives G (envelope (ArithmeticReplacementCodeBudget.gain rate b) (ArithmeticJointWorkerData.logarithm L)).
Proof.
 pose proof (ArithmeticPolynomialTermEnvelope.affine (ArithmeticJointWorkerData.logarithm (Var 0)) 64 G
 (fun _=>L) b ArithmeticJointWorkerData.logarithm_degree HB (fun _=>HL)) as H.
 rewrite ArithmeticJointWorkerData.logarithm_subst in H;exact H.
Defined.
Definition step G b d L (HB:derives G (Le (numeral 5) b)) (HL:derives G (envelope (budget b d) L)) :
 derives G (envelope (budget b (Succ d)) (ArithmeticJointWorkerData.logarithm L)).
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
Definition polynomial_small G L : derives G (Le (numeral 5) (ArithmeticJointWorkerData.logarithm L)).
Proof. eapply transitive;[exact (ArithmeticWorkerPolynomialIteration.polynomial_small G L)|apply level_increases]. Defined.
Definition joint_data_bound G Q b d L C
 (HB:derives G (Le (numeral 5) b)) (HL:derives G (Le (numeral 5) L))
 (HS:derives G (envelope (budget b d) L))
 (HC:derives G (envelope L (ArithmeticBoundedWorkerLimits.source_size Q)))
 (HF:derives G (envelope L C)) :
 derives G (Le (ArithmeticJointWorkerData.next_data Q L C) (Exp (Exp (upper b (Succ d))))).
Proof.
 apply (data_bound G b (Succ d) (ArithmeticJointWorkerData.logarithm L));
 [exact (step G b d L HB HS)|exact (ArithmeticJointWorkerData.envelope_bound G Q L C HL HC HF)].
Defined.
Definition step_sentence:=ArithmeticQuantifierBlocks.alls 3
 (Imp (Le (numeral 5) (Var 2)) (Imp (envelope (budget (Var 2) (Var 1)) (Var 0))
 (envelope (budget (Var 2) (Succ (Var 1))) (ArithmeticJointWorkerData.logarithm (Var 0))))).
Definition step_universal : derives [] step_sentence.
Proof. unfold step_sentence;repeat apply all_intro;do 2 apply imp_intro;apply step;[apply under,here|apply here]. Defined.
Definition bound_sentence:=ArithmeticQuantifierBlocks.alls 4
 (Imp (envelope (budget (Var 3) (Var 2)) (Var 1)) (Imp (envelope (Var 1) (Var 0))
 (Le (Var 0) (Exp (Exp (upper (Var 3) (Var 2))))))).
Definition bound_universal : derives [] bound_sentence.
Proof. unfold bound_sentence;repeat apply all_intro;do 2 apply imp_intro;apply (data_bound _ (Var 3) (Var 2) (Var 1));[apply under,here|apply here]. Defined.
End ArithmeticJointWorkerIteration.
Print Assumptions ArithmeticJointWorkerIteration.step.
Print Assumptions ArithmeticJointWorkerIteration.data_bound.
Print Assumptions ArithmeticJointWorkerIteration.step_universal.
Print Assumptions ArithmeticJointWorkerIteration.bound_universal.

Print Assumptions ArithmeticJointWorkerIteration.joint_data_bound.

Print Assumptions ArithmeticJointWorkerIteration.update.
