(** Initialize a compact call from the parent's actual clock and context
    envelopes. A bounded original context is added without using its full
    code as a fresh logarithmic clock. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticPolynomialShiftEnvelope
 ArithmeticPolynomialTermEnvelope ArithmeticHereditaryNormalSetup
 ArithmeticJointWorkerData ArithmeticJointWorkerIteration ArithmeticJointWorkerHelpers
 ArithmeticJointWorkerReserve ArithmeticJointWorkerState.
Module ArithmeticJointWorkerRestartState.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.

Definition clock G L : derives G (Le L (ArithmeticJointWorkerData.logarithm L)).
Proof. eapply transitive;[apply ArithmeticJointWorkerData.source_log|apply level_increases]. Defined.

Definition sum_clock G L : derives G (Le (next L) (ArithmeticJointWorkerData.logarithm L)).
Proof.
 eapply transitive;[apply next_monotone,ArithmeticJointWorkerData.source_log|].
 apply (ArithmeticPolynomialTermEnvelope.depth_monotone 1 16 ltac:(lia)).
Defined.

Section Restart.
Context (G:list formula) (N K:parameters) (B b h i L C j A D:term)
 (HB:derives G (Le (numeral 5) b))
 (NU:derives G (ArithmeticJointWorkerState.state N B b h i L C))
 (WK:derives G (Le (worker_bound K) (worker_bound N)))
 (SK:derives G (Le (syntax_bound K) B))
 (NK:derives G (Le (normal_bound K) B))
 (EK:derives G (Le (entry_bound K) B))
 (BA:derives G (Le A (worker_bound K))) (BD:derives G (Le D C)).
Let U:=ArithmeticJointWorkerData.logarithm L.
Let beta:=ArithmeticJointWorkerIteration.budget b (Succ i).
Let KW:=ArithmeticPolynomialShiftEnvelope.below G L _ _ WK
 (ArithmeticJointWorkerState.worker G N B b h i L C NU).
Definition context : derives G (envelope U (Add A D)).
Proof.
 eapply enlarge;[apply sum_clock|].
 apply ArithmeticPolynomialShiftEnvelope.sum.
 - exact (ArithmeticPolynomialShiftEnvelope.below G L _ _ BA KW).
 - exact (ArithmeticPolynomialShiftEnvelope.below G L _ _ BD
    (ArithmeticJointWorkerState.context G N B b h i L C NU)).
Defined.

Definition initial : derives G (ArithmeticJointWorkerState.state K B beta j Zero U (Add A D)).
Proof.
 apply and_intro;[apply ArithmeticJointWorkerIteration.polynomial_small|].
 apply and_intro;[apply zero|].
 apply and_intro.
 - apply ArithmeticJointWorkerIteration.initial.
   exact (ArithmeticJointWorkerIteration.step G b i L HB
    (ArithmeticJointWorkerState.logarithm G N B b h i L C NU)).
 - apply and_intro;[eapply enlarge;[apply clock|exact KW]|].
   apply and_intro;[exact context|].
   unfold ArithmeticJointWorkerReserve.helpers;apply and_intro.
   + eapply transitive;[exact SK|apply ArithmeticJointWorkerHelpers.reserve_initial].
   + apply and_intro.
     * eapply transitive;[exact NK|apply ArithmeticJointWorkerHelpers.reserve_initial].
     * eapply transitive;[exact EK|apply ArithmeticJointWorkerHelpers.reserve_initial].
Defined.
End Restart.
End ArithmeticJointWorkerRestartState.
Print Assumptions ArithmeticJointWorkerRestartState.initial.
