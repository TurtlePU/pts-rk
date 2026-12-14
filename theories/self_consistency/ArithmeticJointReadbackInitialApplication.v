(** Application readback with constructed work witnesses and all initial
    numeric reserves. Only literal input readbacks and Apply are supplied. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBounds
 ArithmeticWorkerWorkBudget ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkTransport
 ArithmeticReadbackMassResources ArithmeticReadbackMassBudget ArithmeticBinaryConstructors
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData ArithmeticJointReadbackResources
 ArithmeticJointReadbackInitialResources ArithmeticJointReadbackInitialSetup ArithmeticJointReadbackEntry.
Module ArithmeticJointReadbackInitialApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup
 ArithmeticJointReadbackData.ArithmeticJointReadbackData
 ArithmeticJointReadbackResources.ArithmeticJointReadbackResources
 ArithmeticJointReadbackInitialResources.ArithmeticJointReadbackInitialResources
 ArithmeticJointReadbackInitialSetup.ArithmeticJointReadbackInitialSetup.
Definition output B V M Q H R T S J Z O N L n t v:=result
 (parameters B V M Q H R T S J Z O N L) n t v (fuel Q (ArithmeticWorkerWorkBounds.maximum M)).
Lemma output_rename B V M Q H R T S J Z O N L n t v rho : rename_formula rho (output B V M Q H R T S J Z O N L n t v)=output (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho O) (rename_term rho N) (rename_term rho L) (rename_term rho n) (rename_term rho t) (rename_term rho v).
Proof. unfold output;rewrite result_rename,parameters_rename,fuel_rename,ArithmeticWorkerWorkBounds.maximum_rename;reflexivity. Qed.
Lemma output_subst B V M Q H R T S J Z O N L n t v rho : subst_formula rho (output B V M Q H R T S J Z O N L n t v)=output (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q) (subst_term rho H) (subst_term rho R) (subst_term rho T) (subst_term rho S) (subst_term rho J) (subst_term rho Z) (subst_term rho O) (subst_term rho N) (subst_term rho L) (subst_term rho n) (subst_term rho t) (subst_term rho v).
Proof. unfold output;rewrite result_subst,parameters_subst,fuel_subst,ArithmeticWorkerWorkBounds.maximum_subst;reflexivity. Qed.
Lemma output_bounded B V M Q H R T S J Z O N L n t v : bounded (output B V M Q H R T S J Z O N L n t v).
Proof. apply result_bounded. Qed.
Definition with_work G B V M Q H R T S J Z O N L r n f c F u d U v w
 (HM:derives G (conditions (parameters B V M Q H R T S J Z O N L)))
 (RF:derives G (ArithmeticNormalizedFacts.fact T
   (Succ (normal_bound (parameters B V M Q H R T S J Z O N L))) ArithmeticNormalizedProgram.ReadN [n;f;c;F]))
 (RU:derives G (ArithmeticNormalizedFacts.fact T
   (Succ (normal_bound (parameters B V M Q H R T S J Z O N L))) ArithmeticNormalizedProgram.ReadN [n;u;d;U]))
 (HS:derives G (source (parameters B V M Q H R T S J Z O N L) ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v]))
 (BC:derives G (Le c Q)) (BD:derives G (Le d Q)) (BN:derives G (Le n Q))
 (BA:derives G (Le (binary TApp f u) Q))
 (HW:derives G (worked (parameters B V M Q H R T S J Z O N L) ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v] w))
 (BW:derives G (Le w (ArithmeticWorkerWorkBounds.maximum M))) :
 derives G (output B V M Q H R T S J Z O N L n (binary TApp f u) v).
Proof.
 pose proof (initial G B V M Q H R T S J Z O N L w c n n BW BC BN BN) as HC.
 pose proof (ArithmeticJointReadbackEntry.apply G _ r n f c F u d U v w
 (ArithmeticReadbackMassResources.logarithm Q) (seed_count M Q) (seed_code M Q (ArithmeticWorkerWorkBounds.maximum M))
 HM HC RF RU (ArithmeticReadbackMassResources.logarithm_input G Q d BD) HS HW
 (seed_bound G M Q _ BA) (seed_envelope G M Q (ArithmeticWorkerWorkBounds.maximum M) _ BA)) as HR.
 unfold output;eapply result_enlarge;[exact HM| | |exact HR].
 - exact (output_mass G _ _ _ _ _ _ _ _
   (initial G B V M Q H R T S J Z O N L (ArithmeticWorkerWorkBounds.maximum M) Q n n
     (reflexive _ _) (reflexive _ _) BN BN)).
 - apply fuel_bound;[exact BW|apply successor_monotone;exact BC].
Defined.
Definition apply G B V M Q H R T S J Z O N L r n f c F u d U v
 (HM:derives G (conditions (parameters B V M Q H R T S J Z O N L)))
 (RF:derives G (ArithmeticNormalizedFacts.fact T
   (Succ (normal_bound (parameters B V M Q H R T S J Z O N L))) ArithmeticNormalizedProgram.ReadN [n;f;c;F]))
 (RU:derives G (ArithmeticNormalizedFacts.fact T
   (Succ (normal_bound (parameters B V M Q H R T S J Z O N L))) ArithmeticNormalizedProgram.ReadN [n;u;d;U]))
 (HS:derives G (source (parameters B V M Q H R T S J Z O N L) ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v]))
 (BC:derives G (Le c Q)) (BD:derives G (Le d Q)) (BN:derives G (Le n Q))
 (BA:derives G (Le (binary TApp f u) Q)) :
 derives G (output B V M Q H R T S J Z O N L n (binary TApp f u) v).
Proof.
 pose proof (worker G B V M Q H R T S J Z O N L ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v] eq_refl HM HS) as HC.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename,parameters_rename in PM.
 pose proof (renaming _ _ Datatypes.S RF) as PF;rewrite ArithmeticNormalizedFacts.fact_rename in PF;cbn [map rename_term] in PF.
 pose proof (renaming _ _ Datatypes.S RU) as PU;rewrite ArithmeticNormalizedFacts.fact_rename in PU;cbn [map rename_term] in PU.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite source_rename,parameters_rename in PS;cbn [map rename_term] in PS.
 pose proof (renaming _ _ Datatypes.S BC) as PC;cbn [rename_formula] in PC.
 pose proof (renaming _ _ Datatypes.S BD) as PD;cbn [rename_formula] in PD.
 pose proof (renaming _ _ Datatypes.S BN) as PN;cbn [rename_formula] in PN.
 pose proof (renaming _ _ Datatypes.S BA) as PA;cbn [rename_formula] in PA;rewrite ArithmeticBinaryConstructors.binary_rename in PA.
 unfold ArithmeticWorkerWorkSyntax.result in HC.
 eapply ex_elim;[exact HC|].
 unfold shift_formula;rewrite output_rename,ArithmeticBinaryConstructors.binary_rename.
 eapply with_work;[relax PM| | |relax PS|relax PC|relax PD|relax PN|relax PA|eapply and_right;apply here|].
 - change (derives (map (rename_formula Datatypes.S) G) (ArithmeticNormalizedFacts.fact (shift_term T)
   (Succ (normal_bound (rename_parameters Datatypes.S (parameters B V M Q H R T S J Z O N L))))
   ArithmeticNormalizedProgram.ReadN [shift_term n;shift_term f;shift_term c;shift_term F])) in PF.
   rewrite parameters_rename in PF;relax PF.
 - change (derives (map (rename_formula Datatypes.S) G) (ArithmeticNormalizedFacts.fact (shift_term T)
   (Succ (normal_bound (rename_parameters Datatypes.S (parameters B V M Q H R T S J Z O N L))))
   ArithmeticNormalizedProgram.ReadN [shift_term n;shift_term u;shift_term d;shift_term U])) in PU.
   rewrite parameters_rename in PU;relax PU.
 - eapply ArithmeticWorkerWorkTransport.work_bound;[relax PS|].
   eapply and_left;apply here.
Defined.
End ArithmeticJointReadbackInitialApplication.
Print Assumptions ArithmeticJointReadbackInitialApplication.apply.
