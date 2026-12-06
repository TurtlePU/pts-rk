(** The joint numerical invariant is a bounded formula. One actual worker
    update advances its logarithm, context/data bound and additive helpers. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticTreeCodes
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticHereditaryNormalSetup ArithmeticJointWorkerData
 ArithmeticJointWorkerIteration ArithmeticJointWorkerReserve ArithmeticSupportedLiftInstances ArithmeticSupportedLiftActions.
Module ArithmeticJointWorkerState.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope.
Definition state N B b h i L C:=And (Le (numeral 5) L) (And (Le i h)
 (And (envelope (ArithmeticJointWorkerIteration.budget b i) L)
 (And (envelope L (ArithmeticHereditaryNormalSetup.worker_bound N))
 (And (envelope L C) (ArithmeticJointWorkerReserve.helpers B b h i N))))).
Lemma state_bounded N B b h i L C : bounded (state N B b h i L C).
Proof. unfold state,ArithmeticJointWorkerReserve.helpers;repeat apply bounded_and;constructor. Qed.
Lemma state_rename N B b h i L C f : rename_formula f (state N B b h i L C)=state
 (ArithmeticHereditaryNormalSetup.rename_parameters f N) (rename_term f B) (rename_term f b)
 (rename_term f h) (rename_term f i) (rename_term f L) (rename_term f C).
Proof. unfold state;cbn [rename_formula];rewrite !ArithmeticCallEnvelope.envelope_rename,
 ArithmeticSupportedLiftActions.budget_rename,ArithmeticSupportedLiftActions.helpers_rename;reflexivity. Qed.
Definition logarithm G N B b h i L C (H:derives G (state N B b h i L C)) :
 derives G (envelope (ArithmeticJointWorkerIteration.budget b i) L).
Proof. eapply and_left;do 2 eapply and_right;exact H. Defined.
Definition worker G N B b h i L C (H:derives G (state N B b h i L C)) :
 derives G (envelope L (ArithmeticHereditaryNormalSetup.worker_bound N)).
Proof. eapply and_left;do 3 eapply and_right;exact H. Defined.
Definition context G N B b h i L C (H:derives G (state N B b h i L C)) : derives G (envelope L C).
Proof. eapply and_left;do 4 eapply and_right;exact H. Defined.
Definition helpers G N B b h i L C (H:derives G (state N B b h i L C)) :
 derives G (ArithmeticJointWorkerReserve.helpers B b h i N).
Proof. do 5 eapply and_right;exact H. Defined.
Definition step G N B b h i L C z (HB:derives G (Le (numeral 5) b))
 (HI:derives G (Le (Succ i) h)) (H:derives G (state N B b h i L C)) :
 derives G (state (ArithmeticSupportedLiftInstances.output N L C z) B b h (Succ i)
 (ArithmeticJointWorkerData.logarithm L) (ArithmeticJointWorkerData.next_data N L C)).
Proof.
 pose proof (and_left _ _ _ H) as HL.
 pose proof (logarithm G N B b h i L C H) as HS.
 pose proof (worker G N B b h i L C H) as HN.
 pose proof (context G N B b h i L C H) as HC.
 pose proof (helpers G N B b h i L C H) as HH.
 pose proof (ArithmeticJointWorkerData.envelope_bound G N L C HL HN HC) as HD.
 unfold state;apply and_intro;[apply ArithmeticJointWorkerIteration.polynomial_small|].
 apply and_intro;[exact HI|].
 apply and_intro;[exact (ArithmeticJointWorkerIteration.step G b i L HB HS)|].
 apply and_intro;[exact HD|apply and_intro;[exact HD|]].
 exact (and_right _ _ _ (ArithmeticJointWorkerReserve.step G N B b i h L C (z 0) (z 1) (z 2) (z 3) HB HL HI HS HN HC HH)).
Defined.
End ArithmeticJointWorkerState.
Print Assumptions ArithmeticJointWorkerState.state_bounded.
Print Assumptions ArithmeticJointWorkerState.step.
