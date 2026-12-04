(** Replacement readback from initial literal facts, with work, scope,
    count and support witnesses constructed internally. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentReadbackProgram ArithmeticReadbackFunctionSyntax ArithmeticJointReadback ArithmeticJointReadbackInitialApplication.
Module ArithmeticJointReadbackInitialReplacement.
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
Definition with_work G B V M Q H R T S J Z O Ctab L normal Y I r n k E F t c Tn x v d w
 (HM:derives G (conditions (parameters B V M Q H R T S J Z O Ctab L)))
 (MI:derives G (ArithmeticEnvironmentReadbackProgram.model Y T (Succ (normal_bound (parameters B V M Q H R T S J Z O Ctab L))) I (Succ Y)))
 (HI:derives G (ArithmeticEnvironmentReadbackProgram.fact I (Succ Y) n E F d))
 (RR:derives G (ArithmeticNormalizedFacts.fact T (Succ (normal_bound (parameters B V M Q H R T S J Z O Ctab L))) (ArithmeticReadbackFunctionSyntax.op normal) [k;t;c;Tn]))
 (HS:derives G (source (parameters B V M Q H R T S J Z O Ctab L) ArithmeticWorkerWorkProgram.Replace [r;n;F;Tn;v]))
 (SE:derives G (scoped (parameters B V M Q H R T S J Z O Ctab L) n k E))
 (SF:derives G (scoped (parameters B V M Q H R T S J Z O Ctab L) n k F))
 (RX:derives G (raw (parameters B V M Q H R T S J Z O Ctab L) n E t x))
 (SX:derives G (scope (parameters B V M Q H R T S J Z O Ctab L) n x))
 (BC:derives G (Le c Q))
 (BD:derives G (Le d Q))
 (BN:derives G (Le n Q))
 (BK:derives G (Le k Q))
 (BE:derives G (Le E Q))
 (BF:derives G (Le F Q))
 (BT:derives G (Le t Q))
 (BX:derives G (Le x Q))
 (HW:derives G (worked (parameters B V M Q H R T S J Z O Ctab L) ArithmeticWorkerWorkProgram.Replace [r;n;F;Tn;v] w))
 (BW:derives G (Le w (ArithmeticWorkerWorkBounds.maximum M))) : derives G (ArithmeticJointReadbackInitialApplication.output B V M Q H R T S J Z O Ctab L n x v).
Proof.
 pose proof (initial G B V M Q H R T S J Z O Ctab L w c n k BW BC BN BK) as HC.
 pose proof (ArithmeticJointReadbackEntry.replace_invariant G _ normal Y I r n k E F t c Tn x v w
 (ArithmeticReadbackMassResources.logarithm Q) (seed_count M Q) (seed_code M Q (ArithmeticWorkerWorkBounds.maximum M)) d
 HM HC MI HI (ArithmeticReadbackMassResources.logarithm_input G Q d BD) RR HS HW SE SF RX SX
 (seed_bound G M Q E BE) (seed_bound G M Q F BF) (seed_bound G M Q t BT) (seed_bound G M Q x BX)
 (seed_envelope G M Q (ArithmeticWorkerWorkBounds.maximum M) E BE)
 (seed_envelope G M Q (ArithmeticWorkerWorkBounds.maximum M) t BT)
 (seed_envelope G M Q (ArithmeticWorkerWorkBounds.maximum M) x BX)) as HR.
 pose proof (ArithmeticJointReadback.replace G _ normal r n k E F t c Tn x v w
 (ArithmeticReadbackMassResources.logarithm Q) (Succ c) (seed_count M Q) (seed_code M Q (ArithmeticWorkerWorkBounds.maximum M)) HM HR) as HO.
 unfold ArithmeticJointReadbackInitialApplication.output;eapply result_enlarge;[exact HM| | |exact HO].
 - exact (output_mass G _ _ _ _ _ _ _ _
   (initial G B V M Q H R T S J Z O Ctab L (ArithmeticWorkerWorkBounds.maximum M) Q n k
    (reflexive _ _) (reflexive _ _) BN BK)).
 - apply fuel_bound;[exact BW|apply successor_monotone;exact BC].
Defined.
Definition replace G B V M Q H R T S J Z O Ctab L normal Y I r n k E F t c Tn x v d
 (HM:derives G (conditions (parameters B V M Q H R T S J Z O Ctab L)))
 (MI:derives G (ArithmeticEnvironmentReadbackProgram.model Y T (Succ (normal_bound (parameters B V M Q H R T S J Z O Ctab L))) I (Succ Y)))
 (HI:derives G (ArithmeticEnvironmentReadbackProgram.fact I (Succ Y) n E F d))
 (RR:derives G (ArithmeticNormalizedFacts.fact T (Succ (normal_bound (parameters B V M Q H R T S J Z O Ctab L))) (ArithmeticReadbackFunctionSyntax.op normal) [k;t;c;Tn]))
 (HS:derives G (source (parameters B V M Q H R T S J Z O Ctab L) ArithmeticWorkerWorkProgram.Replace [r;n;F;Tn;v]))
 (SE:derives G (scoped (parameters B V M Q H R T S J Z O Ctab L) n k E))
 (SF:derives G (scoped (parameters B V M Q H R T S J Z O Ctab L) n k F))
 (RX:derives G (raw (parameters B V M Q H R T S J Z O Ctab L) n E t x))
 (SX:derives G (scope (parameters B V M Q H R T S J Z O Ctab L) n x))
 (BC:derives G (Le c Q))
 (BD:derives G (Le d Q))
 (BN:derives G (Le n Q))
 (BK:derives G (Le k Q))
 (BE:derives G (Le E Q))
 (BF:derives G (Le F Q))
 (BT:derives G (Le t Q))
 (BX:derives G (Le x Q)) : derives G (ArithmeticJointReadbackInitialApplication.output B V M Q H R T S J Z O Ctab L n x v).
Proof.
 pose proof (worker G B V M Q H R T S J Z O Ctab L ArithmeticWorkerWorkProgram.Replace [r;n;F;Tn;v] eq_refl HM HS) as HC.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename,parameters_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S MI) as PMI;rewrite ArithmeticEnvironmentReadbackProgram.model_rename in PMI;cbn [map rename_term] in PMI.
 rewrite normal_bound_rename in PMI.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite ArithmeticEnvironmentReadbackProgram.fact_rename in PHI;cbn [map rename_term] in PHI.
 pose proof (renaming _ _ Datatypes.S RR) as PRR;rewrite ArithmeticNormalizedFacts.fact_rename in PRR;cbn [map rename_term] in PRR.
 rewrite normal_bound_rename in PRR.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite source_rename,parameters_rename in PHS;cbn [map rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S SE) as PSE;rewrite scoped_rename,parameters_rename in PSE;cbn [map rename_term] in PSE.
 pose proof (renaming _ _ Datatypes.S SF) as PSF;rewrite scoped_rename,parameters_rename in PSF;cbn [map rename_term] in PSF.
 pose proof (renaming _ _ Datatypes.S RX) as PRX;rewrite raw_rename,parameters_rename in PRX;cbn [map rename_term] in PRX.
 pose proof (renaming _ _ Datatypes.S SX) as PSX;rewrite scope_rename,parameters_rename in PSX;cbn [map rename_term] in PSX.
 pose proof (renaming _ _ Datatypes.S BC) as PBC;cbn [rename_formula] in PBC.
 pose proof (renaming _ _ Datatypes.S BD) as PBD;cbn [rename_formula] in PBD.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN.
 pose proof (renaming _ _ Datatypes.S BK) as PBK;cbn [rename_formula] in PBK.
 pose proof (renaming _ _ Datatypes.S BE) as PBE;cbn [rename_formula] in PBE.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT.
 pose proof (renaming _ _ Datatypes.S BX) as PBX;cbn [rename_formula] in PBX.
 unfold ArithmeticWorkerWorkSyntax.result in HC.
 eapply ex_elim;[exact HC|].
 unfold shift_formula;rewrite ArithmeticJointReadbackInitialApplication.output_rename.
 eapply with_work;
 [relax PHM|relax PMI|relax PHI|relax PRR|relax PHS|relax PSE|relax PSF|relax PRX|relax PSX|relax PBC|relax PBD|relax PBN|relax PBK|relax PBE|relax PBF|relax PBT|relax PBX|eapply and_right;apply here|].
 eapply ArithmeticWorkerWorkTransport.work_bound;[relax PHS|eapply and_left;apply here].
Defined.
End ArithmeticJointReadbackInitialReplacement.
Print Assumptions ArithmeticJointReadbackInitialReplacement.replace.
