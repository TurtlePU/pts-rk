(** Exact affine restart bounds. Restarting at a previously proved clock
    envelope costs one further affine step, rather than another exponent. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticMultiplicationLaws
 ArithmeticExponentLaws ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticReplacementCodeBudget
 ArithmeticAffineIterationEnvelope ArithmeticJointWorkerIteration
 ArithmeticJointWorkerData ArithmeticBoundedWorkerLimits.
Module ArithmeticJointWorkerRestart.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope.

Definition affine G a b i j : derives G (Le
 (ArithmeticAffineIterationEnvelope.value a (ArithmeticAffineIterationEnvelope.value a b i) j)
 (ArithmeticAffineIterationEnvelope.value a b (Succ (Add i j)))).
Proof.
 unfold ArithmeticAffineIterationEnvelope.value.
 eapply transitive;[apply ArithmeticReplacementCodeBudget.compose|].
 apply ArithmeticReplacementCodeBudget.monotone.
 eapply right_equality.
 - eapply ArithmeticEquality.transitivity.
   + apply addition_left,symmetry,ArithmeticMultiplicationLaws.distribute_right.
   + apply symmetry;apply arithmetic,multiplication_successor.
 - eapply left_equality.
   + eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
     apply successor;apply arithmetic,addition_zero.
   + apply ArithmeticAdditionOrder.right_monotone,
       ArithmeticSuccessorDeductions.successor_monotone,zero.
Defined.

Definition budget G b i j : derives G (Le
 (ArithmeticJointWorkerIteration.budget (ArithmeticJointWorkerIteration.budget b i) j)
 (ArithmeticJointWorkerIteration.budget b (Succ (Add i j)))).
Proof. apply affine. Defined.

Definition bounded_budget G b i j h (HH:derives G (Le (Succ (Add i j)) h)) :
 derives G (Le
 (ArithmeticJointWorkerIteration.budget (ArithmeticJointWorkerIteration.budget b i) j)
 (ArithmeticJointWorkerIteration.budget b h)).
Proof. eapply transitive;[apply budget|apply ArithmeticJointWorkerIteration.monotone;exact HH]. Defined.

Definition data_limit b h:=Exp (Exp (ArithmeticJointWorkerIteration.budget b h)).

Definition data_monotone G b i j (HI:derives G (Le i j)) :
 derives G (Le (data_limit b i) (data_limit b j)).
Proof. do 2 apply ArithmeticExponentLaws.monotone;
 apply ArithmeticJointWorkerIteration.monotone;exact HI. Defined.

Definition logarithm G b d L
 (HL:derives G (envelope (ArithmeticJointWorkerIteration.budget b d) L)) :
 derives G (Le L (Exp (ArithmeticJointWorkerIteration.budget b d))).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact HL]. Defined.

Definition data G b d L C
 (HL:derives G (envelope (ArithmeticJointWorkerIteration.budget b d) L))
 (HC:derives G (envelope L C)) : derives G (Le C (data_limit b d)).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[exact HC|apply ArithmeticExponentLaws.monotone;exact (logarithm G b d L HL)].
Defined.

Definition update G Q b d L C
 (HB:derives G (Le (numeral 5) b)) (HL:derives G (Le (numeral 5) L))
 (HS:derives G (envelope (ArithmeticJointWorkerIteration.budget b d) L))
 (HC:derives G (envelope L (ArithmeticBoundedWorkerLimits.source_size Q)))
 (HF:derives G (envelope L C)) :
 derives G (Le (ArithmeticJointWorkerData.next_data Q L C) (data_limit b (Succ d))).
Proof.
 apply (data G b (Succ d) (ArithmeticJointWorkerData.logarithm L));
 [exact (ArithmeticJointWorkerIteration.step G b d L HB HS)|
 exact (ArithmeticJointWorkerData.envelope_bound G Q L C HL HC HF)].
Defined.

Definition restart G b i j h (HH:derives G (Le (Succ (Add i j)) h)) :
 derives G (Le (data_limit (ArithmeticJointWorkerIteration.budget b i) j) (data_limit b h)).
Proof. do 2 apply ArithmeticExponentLaws.monotone;apply bounded_budget;exact HH. Defined.
End ArithmeticJointWorkerRestart.
Print Assumptions ArithmeticJointWorkerRestart.affine.
Print Assumptions ArithmeticJointWorkerRestart.update.
Print Assumptions ArithmeticJointWorkerRestart.restart.
