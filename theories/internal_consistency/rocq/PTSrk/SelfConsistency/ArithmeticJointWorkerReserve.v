(** A single bounded-depth resource step for data and all worker-model
    helper carriers. The depth occurs in arithmetic terms, not tower height. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticMultiplicationOrder
 ArithmeticExponentLaws ArithmeticCallBounds ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup ArithmeticBoundedWorkerLimits ArithmeticJointWorkerData
 ArithmeticJointWorkerIteration ArithmeticJointWorkerRestart ArithmeticJointWorkerHelpers.
Module ArithmeticJointWorkerReserve.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition data_limit b h:=Exp (Exp (ArithmeticJointWorkerIteration.budget b h)).
Definition increment b h:=ArithmeticTermTowerBounds.iterate ArithmeticJointWorkerHelpers.height (data_limit b h).
Definition helper_limit B b h d:=ArithmeticJointWorkerHelpers.reserve B (increment b h) d.
Definition data_monotone G b d h (HD:derives G (Le d h)) : derives G (Le (data_limit b d) (data_limit b h)).
Proof. apply ArithmeticJointWorkerRestart.data_monotone;exact HD. Defined.
Definition logarithm_limit G b d h L (HD:derives G (Le d h))
 (HL:derives G (envelope (ArithmeticJointWorkerIteration.budget b d) L)) : derives G (Le L (data_limit b h)).
Proof.
 eapply transitive;[exact (ArithmeticJointWorkerRestart.logarithm G b d L HL)|].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower|apply data_monotone;exact HD].
Defined.
Definition field_limit G b d h L C (HD:derives G (Le d h))
 (HL:derives G (envelope (ArithmeticJointWorkerIteration.budget b d) L))
 (HC:derives G (envelope L C)) : derives G (Le C (data_limit b h)).
Proof. eapply transitive;[exact (ArithmeticJointWorkerRestart.data G b d L C HL HC)|apply data_monotone;exact HD]. Defined.
Definition update_limit G Q b d h L C
 (HB:derives G (Le (numeral 5) b)) (HL:derives G (Le (numeral 5) L))
 (HD:derives G (Le (Succ d) h))
 (HS:derives G (envelope (ArithmeticJointWorkerIteration.budget b d) L))
 (HC:derives G (envelope L (worker_bound Q))) (HF:derives G (envelope L C)) :
 derives G (Le (ArithmeticJointWorkerData.next_data Q L C) (data_limit b h)).
Proof. eapply transitive;[exact (ArithmeticJointWorkerRestart.update G Q b d L C HB HL HS HC HF)|apply data_monotone;exact HD]. Defined.
Definition increment_bound G Q b d h L C
 (HB:derives G (Le (numeral 5) b)) (HL:derives G (Le (numeral 5) L))
 (HD:derives G (Le (Succ d) h))
 (HS:derives G (envelope (ArithmeticJointWorkerIteration.budget b d) L))
 (HC:derives G (envelope L (worker_bound Q))) (HF:derives G (envelope L C)) :
 derives G (Le (ArithmeticJointWorkerHelpers.allowance (worker_bound Q) L (ArithmeticJointWorkerData.next_data Q L C)) (increment b h)).
Proof.
 pose proof (ArithmeticCallBounds.forget_successor G d h HD) as HD0.
 apply ArithmeticJointWorkerHelpers.allowance_bound.
 - exact (field_limit G b d h L (worker_bound Q) HD0 HS HC).
 - exact (logarithm_limit G b d h L HD0 HS).
 - exact (update_limit G Q b d h L C HB HL HD HS HC HF).
Defined.
Definition helpers B b h d Q:=And (Le (syntax_bound Q) (helper_limit B b h d))
 (And (Le (normal_bound Q) (helper_limit B b h d)) (Le (entry_bound Q) (helper_limit B b h d))).
Definition step G Q B b d h L C R N T A
 (HB:derives G (Le (numeral 5) b)) (HL:derives G (Le (numeral 5) L))
 (HD:derives G (Le (Succ d) h))
 (HS:derives G (envelope (ArithmeticJointWorkerIteration.budget b d) L))
 (HC:derives G (envelope L (worker_bound Q))) (HF:derives G (envelope L C))
 (HH:derives G (helpers B b h d Q)) :
 derives G (And (Le (ArithmeticJointWorkerData.next_data Q L C) (data_limit b h))
 (helpers B b h (Succ d) (ArithmeticJointWorkerHelpers.instance Q L (ArithmeticJointWorkerData.next_data Q L C) R N T A))).
Proof.
 pose proof (increment_bound G Q b d h L C HB HL HD HS HC HF) as HA.
 apply and_intro;[exact (update_limit G Q b d h L C HB HL HD HS HC HF)|].
 unfold helpers;apply and_intro.
 - eapply ArithmeticJointWorkerHelpers.syntax_reserve;[eapply and_left;exact HH|exact HA].
 - apply and_intro.
   + eapply ArithmeticJointWorkerHelpers.normal_reserve;[eapply and_left;eapply and_right;exact HH|exact HA].
   + eapply ArithmeticJointWorkerHelpers.entry_reserve;[eapply and_right;eapply and_right;exact HH|exact HA].
Defined.
End ArithmeticJointWorkerReserve.
Print Assumptions ArithmeticJointWorkerReserve.increment_bound.
Print Assumptions ArithmeticJointWorkerReserve.step.
