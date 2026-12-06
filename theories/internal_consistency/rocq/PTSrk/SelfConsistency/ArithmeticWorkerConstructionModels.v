(** EA constructs all nineteen tables at the explicit acyclic bounds.
    The only supplied package is original source normality; no destination
    computation, family totality or model existence is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticHereditaryNormalSetup ArithmeticIteratedEnvironmentBounds ArithmeticWorkerConstructionLimits ArithmeticWorkerConstructionModelConditions ArithmeticWorkerConstructionModelSyntax ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticOffsetShiftProgram ArithmeticOffsetEnvironmentProgram ArithmeticEnvironmentMapProgram.
Module ArithmeticWorkerConstructionModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticWorkerConstructionLimits.ArithmeticWorkerConstructionLimits ArithmeticWorkerConstructionModelSyntax.ArithmeticWorkerConstructionModelSyntax.
Lemma capacity_rename f t : rename_term f (capacity t)=capacity (rename_term f t). Proof. reflexivity. Qed.
Definition after_19 G Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (BS:derives G (Le S (capacity (Succ (lift_completion Q)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q) (S) (Succ (lift_completion Q)) U (Succ (lift_completion Q))))
 (BU:derives G (Le U (capacity (Succ (lift_completion Q)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_map Q) (O) (Succ (lift_offset Q)) M (Succ (lift_map Q))))
 (BM:derives G (Le M (capacity (Succ (lift_map Q)))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_append Q) (Zero) (Zero) F (Succ (lift_append Q))))
 (BF:derives G (Le F (capacity (Succ (lift_append Q)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (lift_target Q) (S) (Succ (lift_completion Q)) V (Succ (lift_target Q))))
 (BV:derives G (Le V (capacity (Succ (lift_target Q)))))
 (MI:derives G (ArithmeticVariableEnvironmentProgram.model (lift_completion Q) (S) (Succ (lift_completion Q)) I (Succ (lift_completion Q))))
 (BI:derives G (Le I (capacity (Succ (lift_completion Q)))))
 (MR2:derives G (ArithmeticCheckerFacts.model (transport_syntax Q) R2 (Succ (transport_syntax Q))))
 (BR2:derives G (Le R2 (capacity (Succ (transport_syntax Q)))))
 (MT2:derives G (ArithmeticHereditaryFacts.model (transport_worker Q) (R2) (Succ (transport_syntax Q)) T2 (Succ (transport_worker Q))))
 (BT2:derives G (Le T2 (capacity (Succ (transport_worker Q)))))
 (MS2:derives G (ArithmeticCheckerFacts.model (transport_completion Q) S2 (Succ (transport_completion Q))))
 (BS2:derives G (Le S2 (capacity (Succ (transport_completion Q)))))
 (MM2:derives G (ArithmeticEnvironmentMapProgram.model (transport_map Q) (S2) (Succ (transport_completion Q)) M2 (Succ (transport_map Q))))
 (BM2:derives G (Le M2 (capacity (Succ (transport_map Q)))))
 (MU2:derives G (ArithmeticHereditaryFacts.model (transport_lookup Q) (R2) (Succ (transport_syntax Q)) U2 (Succ (transport_lookup Q))))
 (BU2:derives G (Le U2 (capacity (Succ (transport_lookup Q)))))
 (MV2:derives G (ArithmeticHereditaryFacts.model (destination Q) (S2) (Succ (transport_completion Q)) V2 (Succ (destination Q))))
 (BV2:derives G (Le V2 (capacity (Succ (destination Q)))))
: derives G (package Q).
Proof.
 eapply introduce.
 - eapply transitive;[exact BR0|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BR1|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BH1|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BA1|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BT1|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BA|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BO|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BS|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BU|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BM|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BF|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BV|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BI|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BR2|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BT2|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BS2|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BM2|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BU2|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BV2|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - apply ArithmeticWorkerConstructionModelConditions.from_models;assumption.
Defined.
Definition after_18 G Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (BS:derives G (Le S (capacity (Succ (lift_completion Q)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q) (S) (Succ (lift_completion Q)) U (Succ (lift_completion Q))))
 (BU:derives G (Le U (capacity (Succ (lift_completion Q)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_map Q) (O) (Succ (lift_offset Q)) M (Succ (lift_map Q))))
 (BM:derives G (Le M (capacity (Succ (lift_map Q)))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_append Q) (Zero) (Zero) F (Succ (lift_append Q))))
 (BF:derives G (Le F (capacity (Succ (lift_append Q)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (lift_target Q) (S) (Succ (lift_completion Q)) V (Succ (lift_target Q))))
 (BV:derives G (Le V (capacity (Succ (lift_target Q)))))
 (MI:derives G (ArithmeticVariableEnvironmentProgram.model (lift_completion Q) (S) (Succ (lift_completion Q)) I (Succ (lift_completion Q))))
 (BI:derives G (Le I (capacity (Succ (lift_completion Q)))))
 (MR2:derives G (ArithmeticCheckerFacts.model (transport_syntax Q) R2 (Succ (transport_syntax Q))))
 (BR2:derives G (Le R2 (capacity (Succ (transport_syntax Q)))))
 (MT2:derives G (ArithmeticHereditaryFacts.model (transport_worker Q) (R2) (Succ (transport_syntax Q)) T2 (Succ (transport_worker Q))))
 (BT2:derives G (Le T2 (capacity (Succ (transport_worker Q)))))
 (MS2:derives G (ArithmeticCheckerFacts.model (transport_completion Q) S2 (Succ (transport_completion Q))))
 (BS2:derives G (Le S2 (capacity (Succ (transport_completion Q)))))
 (MM2:derives G (ArithmeticEnvironmentMapProgram.model (transport_map Q) (S2) (Succ (transport_completion Q)) M2 (Succ (transport_map Q))))
 (BM2:derives G (Le M2 (capacity (Succ (transport_map Q)))))
 (MU2:derives G (ArithmeticHereditaryFacts.model (transport_lookup Q) (R2) (Succ (transport_syntax Q)) U2 (Succ (transport_lookup Q))))
 (BU2:derives G (Le U2 (capacity (Succ (transport_lookup Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;rewrite !successor_rename,!lift_offset_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite capacity_rename,successor_rename,lift_offset_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;rewrite !successor_rename,!lift_completion_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite capacity_rename,successor_rename,lift_completion_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;rewrite !successor_rename,!lift_completion_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite capacity_rename,successor_rename,lift_completion_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MM) as PMM;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMM;rewrite !successor_rename,!lift_map_rename,!lift_offset_rename in PMM.
 pose proof (renaming _ _ Datatypes.S BM) as PBM;cbn [rename_formula] in PBM;rewrite capacity_rename,successor_rename,lift_map_rename in PBM.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMF;rewrite !successor_rename,!lift_append_rename in PMF.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;rewrite capacity_rename,successor_rename,lift_append_rename in PBF.
 pose proof (renaming _ _ Datatypes.S MV) as PMV;rewrite ArithmeticHereditaryFacts.model_rename in PMV;rewrite !successor_rename,!lift_target_rename,!lift_completion_rename in PMV.
 pose proof (renaming _ _ Datatypes.S BV) as PBV;cbn [rename_formula] in PBV;rewrite capacity_rename,successor_rename,lift_target_rename in PBV.
 pose proof (renaming _ _ Datatypes.S MI) as PMI;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMI;rewrite !successor_rename,!lift_completion_rename in PMI.
 pose proof (renaming _ _ Datatypes.S BI) as PBI;cbn [rename_formula] in PBI;rewrite capacity_rename,successor_rename,lift_completion_rename in PBI.
 pose proof (renaming _ _ Datatypes.S MR2) as PMR2;rewrite ArithmeticCheckerFacts.model_rename in PMR2;rewrite !successor_rename,!transport_syntax_rename in PMR2.
 pose proof (renaming _ _ Datatypes.S BR2) as PBR2;cbn [rename_formula] in PBR2;rewrite capacity_rename,successor_rename,transport_syntax_rename in PBR2.
 pose proof (renaming _ _ Datatypes.S MT2) as PMT2;rewrite ArithmeticHereditaryFacts.model_rename in PMT2;rewrite !successor_rename,!transport_worker_rename,!transport_syntax_rename in PMT2.
 pose proof (renaming _ _ Datatypes.S BT2) as PBT2;cbn [rename_formula] in PBT2;rewrite capacity_rename,successor_rename,transport_worker_rename in PBT2.
 pose proof (renaming _ _ Datatypes.S MS2) as PMS2;rewrite ArithmeticCheckerFacts.model_rename in PMS2;rewrite !successor_rename,!transport_completion_rename in PMS2.
 pose proof (renaming _ _ Datatypes.S BS2) as PBS2;cbn [rename_formula] in PBS2;rewrite capacity_rename,successor_rename,transport_completion_rename in PBS2.
 pose proof (renaming _ _ Datatypes.S MM2) as PMM2;rewrite ArithmeticEnvironmentMapProgram.model_rename in PMM2;rewrite !successor_rename,!transport_map_rename,!transport_completion_rename in PMM2.
 pose proof (renaming _ _ Datatypes.S BM2) as PBM2;cbn [rename_formula] in PBM2;rewrite capacity_rename,successor_rename,transport_map_rename in PBM2.
 pose proof (renaming _ _ Datatypes.S MU2) as PMU2;rewrite ArithmeticHereditaryFacts.model_rename in PMU2;rewrite !successor_rename,!transport_lookup_rename,!transport_syntax_rename in PMU2.
 pose proof (renaming _ _ Datatypes.S BU2) as PBU2;cbn [rename_formula] in PBU2;rewrite capacity_rename,successor_rename,transport_lookup_rename in PBU2.
 pose proof (ArithmeticHereditaryFacts.exists_model G (destination Q) (S2) (Succ (transport_completion Q)) (Succ (destination Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!destination_rename,!transport_completion_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_19 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (shift_term M) (shift_term F) (shift_term V) (shift_term I) (shift_term R2) (shift_term T2) (shift_term S2) (shift_term M2) (shift_term U2) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|apply under;exact PMO|apply under;exact PBO|apply under;exact PMS|apply under;exact PBS|apply under;exact PMU|apply under;exact PBU|apply under;exact PMM|apply under;exact PBM|apply under;exact PMF|apply under;exact PBF|apply under;exact PMV|apply under;exact PBV|apply under;exact PMI|apply under;exact PBI|apply under;exact PMR2|apply under;exact PBR2|apply under;exact PMT2|apply under;exact PBT2|apply under;exact PMS2|apply under;exact PBS2|apply under;exact PMM2|apply under;exact PBM2|apply under;exact PMU2|apply under;exact PBU2|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_17 G Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (BS:derives G (Le S (capacity (Succ (lift_completion Q)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q) (S) (Succ (lift_completion Q)) U (Succ (lift_completion Q))))
 (BU:derives G (Le U (capacity (Succ (lift_completion Q)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_map Q) (O) (Succ (lift_offset Q)) M (Succ (lift_map Q))))
 (BM:derives G (Le M (capacity (Succ (lift_map Q)))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_append Q) (Zero) (Zero) F (Succ (lift_append Q))))
 (BF:derives G (Le F (capacity (Succ (lift_append Q)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (lift_target Q) (S) (Succ (lift_completion Q)) V (Succ (lift_target Q))))
 (BV:derives G (Le V (capacity (Succ (lift_target Q)))))
 (MI:derives G (ArithmeticVariableEnvironmentProgram.model (lift_completion Q) (S) (Succ (lift_completion Q)) I (Succ (lift_completion Q))))
 (BI:derives G (Le I (capacity (Succ (lift_completion Q)))))
 (MR2:derives G (ArithmeticCheckerFacts.model (transport_syntax Q) R2 (Succ (transport_syntax Q))))
 (BR2:derives G (Le R2 (capacity (Succ (transport_syntax Q)))))
 (MT2:derives G (ArithmeticHereditaryFacts.model (transport_worker Q) (R2) (Succ (transport_syntax Q)) T2 (Succ (transport_worker Q))))
 (BT2:derives G (Le T2 (capacity (Succ (transport_worker Q)))))
 (MS2:derives G (ArithmeticCheckerFacts.model (transport_completion Q) S2 (Succ (transport_completion Q))))
 (BS2:derives G (Le S2 (capacity (Succ (transport_completion Q)))))
 (MM2:derives G (ArithmeticEnvironmentMapProgram.model (transport_map Q) (S2) (Succ (transport_completion Q)) M2 (Succ (transport_map Q))))
 (BM2:derives G (Le M2 (capacity (Succ (transport_map Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;rewrite !successor_rename,!lift_offset_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite capacity_rename,successor_rename,lift_offset_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;rewrite !successor_rename,!lift_completion_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite capacity_rename,successor_rename,lift_completion_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;rewrite !successor_rename,!lift_completion_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite capacity_rename,successor_rename,lift_completion_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MM) as PMM;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMM;rewrite !successor_rename,!lift_map_rename,!lift_offset_rename in PMM.
 pose proof (renaming _ _ Datatypes.S BM) as PBM;cbn [rename_formula] in PBM;rewrite capacity_rename,successor_rename,lift_map_rename in PBM.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMF;rewrite !successor_rename,!lift_append_rename in PMF.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;rewrite capacity_rename,successor_rename,lift_append_rename in PBF.
 pose proof (renaming _ _ Datatypes.S MV) as PMV;rewrite ArithmeticHereditaryFacts.model_rename in PMV;rewrite !successor_rename,!lift_target_rename,!lift_completion_rename in PMV.
 pose proof (renaming _ _ Datatypes.S BV) as PBV;cbn [rename_formula] in PBV;rewrite capacity_rename,successor_rename,lift_target_rename in PBV.
 pose proof (renaming _ _ Datatypes.S MI) as PMI;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMI;rewrite !successor_rename,!lift_completion_rename in PMI.
 pose proof (renaming _ _ Datatypes.S BI) as PBI;cbn [rename_formula] in PBI;rewrite capacity_rename,successor_rename,lift_completion_rename in PBI.
 pose proof (renaming _ _ Datatypes.S MR2) as PMR2;rewrite ArithmeticCheckerFacts.model_rename in PMR2;rewrite !successor_rename,!transport_syntax_rename in PMR2.
 pose proof (renaming _ _ Datatypes.S BR2) as PBR2;cbn [rename_formula] in PBR2;rewrite capacity_rename,successor_rename,transport_syntax_rename in PBR2.
 pose proof (renaming _ _ Datatypes.S MT2) as PMT2;rewrite ArithmeticHereditaryFacts.model_rename in PMT2;rewrite !successor_rename,!transport_worker_rename,!transport_syntax_rename in PMT2.
 pose proof (renaming _ _ Datatypes.S BT2) as PBT2;cbn [rename_formula] in PBT2;rewrite capacity_rename,successor_rename,transport_worker_rename in PBT2.
 pose proof (renaming _ _ Datatypes.S MS2) as PMS2;rewrite ArithmeticCheckerFacts.model_rename in PMS2;rewrite !successor_rename,!transport_completion_rename in PMS2.
 pose proof (renaming _ _ Datatypes.S BS2) as PBS2;cbn [rename_formula] in PBS2;rewrite capacity_rename,successor_rename,transport_completion_rename in PBS2.
 pose proof (renaming _ _ Datatypes.S MM2) as PMM2;rewrite ArithmeticEnvironmentMapProgram.model_rename in PMM2;rewrite !successor_rename,!transport_map_rename,!transport_completion_rename in PMM2.
 pose proof (renaming _ _ Datatypes.S BM2) as PBM2;cbn [rename_formula] in PBM2;rewrite capacity_rename,successor_rename,transport_map_rename in PBM2.
 pose proof (ArithmeticHereditaryFacts.exists_model G (transport_lookup Q) (R2) (Succ (transport_syntax Q)) (Succ (transport_lookup Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!transport_lookup_rename,!transport_syntax_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_18 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (shift_term M) (shift_term F) (shift_term V) (shift_term I) (shift_term R2) (shift_term T2) (shift_term S2) (shift_term M2) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|apply under;exact PMO|apply under;exact PBO|apply under;exact PMS|apply under;exact PBS|apply under;exact PMU|apply under;exact PBU|apply under;exact PMM|apply under;exact PBM|apply under;exact PMF|apply under;exact PBF|apply under;exact PMV|apply under;exact PBV|apply under;exact PMI|apply under;exact PBI|apply under;exact PMR2|apply under;exact PBR2|apply under;exact PMT2|apply under;exact PBT2|apply under;exact PMS2|apply under;exact PBS2|apply under;exact PMM2|apply under;exact PBM2|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_16 G Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (BS:derives G (Le S (capacity (Succ (lift_completion Q)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q) (S) (Succ (lift_completion Q)) U (Succ (lift_completion Q))))
 (BU:derives G (Le U (capacity (Succ (lift_completion Q)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_map Q) (O) (Succ (lift_offset Q)) M (Succ (lift_map Q))))
 (BM:derives G (Le M (capacity (Succ (lift_map Q)))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_append Q) (Zero) (Zero) F (Succ (lift_append Q))))
 (BF:derives G (Le F (capacity (Succ (lift_append Q)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (lift_target Q) (S) (Succ (lift_completion Q)) V (Succ (lift_target Q))))
 (BV:derives G (Le V (capacity (Succ (lift_target Q)))))
 (MI:derives G (ArithmeticVariableEnvironmentProgram.model (lift_completion Q) (S) (Succ (lift_completion Q)) I (Succ (lift_completion Q))))
 (BI:derives G (Le I (capacity (Succ (lift_completion Q)))))
 (MR2:derives G (ArithmeticCheckerFacts.model (transport_syntax Q) R2 (Succ (transport_syntax Q))))
 (BR2:derives G (Le R2 (capacity (Succ (transport_syntax Q)))))
 (MT2:derives G (ArithmeticHereditaryFacts.model (transport_worker Q) (R2) (Succ (transport_syntax Q)) T2 (Succ (transport_worker Q))))
 (BT2:derives G (Le T2 (capacity (Succ (transport_worker Q)))))
 (MS2:derives G (ArithmeticCheckerFacts.model (transport_completion Q) S2 (Succ (transport_completion Q))))
 (BS2:derives G (Le S2 (capacity (Succ (transport_completion Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;rewrite !successor_rename,!lift_offset_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite capacity_rename,successor_rename,lift_offset_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;rewrite !successor_rename,!lift_completion_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite capacity_rename,successor_rename,lift_completion_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;rewrite !successor_rename,!lift_completion_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite capacity_rename,successor_rename,lift_completion_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MM) as PMM;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMM;rewrite !successor_rename,!lift_map_rename,!lift_offset_rename in PMM.
 pose proof (renaming _ _ Datatypes.S BM) as PBM;cbn [rename_formula] in PBM;rewrite capacity_rename,successor_rename,lift_map_rename in PBM.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMF;rewrite !successor_rename,!lift_append_rename in PMF.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;rewrite capacity_rename,successor_rename,lift_append_rename in PBF.
 pose proof (renaming _ _ Datatypes.S MV) as PMV;rewrite ArithmeticHereditaryFacts.model_rename in PMV;rewrite !successor_rename,!lift_target_rename,!lift_completion_rename in PMV.
 pose proof (renaming _ _ Datatypes.S BV) as PBV;cbn [rename_formula] in PBV;rewrite capacity_rename,successor_rename,lift_target_rename in PBV.
 pose proof (renaming _ _ Datatypes.S MI) as PMI;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMI;rewrite !successor_rename,!lift_completion_rename in PMI.
 pose proof (renaming _ _ Datatypes.S BI) as PBI;cbn [rename_formula] in PBI;rewrite capacity_rename,successor_rename,lift_completion_rename in PBI.
 pose proof (renaming _ _ Datatypes.S MR2) as PMR2;rewrite ArithmeticCheckerFacts.model_rename in PMR2;rewrite !successor_rename,!transport_syntax_rename in PMR2.
 pose proof (renaming _ _ Datatypes.S BR2) as PBR2;cbn [rename_formula] in PBR2;rewrite capacity_rename,successor_rename,transport_syntax_rename in PBR2.
 pose proof (renaming _ _ Datatypes.S MT2) as PMT2;rewrite ArithmeticHereditaryFacts.model_rename in PMT2;rewrite !successor_rename,!transport_worker_rename,!transport_syntax_rename in PMT2.
 pose proof (renaming _ _ Datatypes.S BT2) as PBT2;cbn [rename_formula] in PBT2;rewrite capacity_rename,successor_rename,transport_worker_rename in PBT2.
 pose proof (renaming _ _ Datatypes.S MS2) as PMS2;rewrite ArithmeticCheckerFacts.model_rename in PMS2;rewrite !successor_rename,!transport_completion_rename in PMS2.
 pose proof (renaming _ _ Datatypes.S BS2) as PBS2;cbn [rename_formula] in PBS2;rewrite capacity_rename,successor_rename,transport_completion_rename in PBS2.
 pose proof (ArithmeticEnvironmentMapProgram.exists_model G (transport_map Q) (S2) (Succ (transport_completion Q)) (Succ (transport_map Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!transport_map_rename,!transport_completion_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_17 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (shift_term M) (shift_term F) (shift_term V) (shift_term I) (shift_term R2) (shift_term T2) (shift_term S2) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|apply under;exact PMO|apply under;exact PBO|apply under;exact PMS|apply under;exact PBS|apply under;exact PMU|apply under;exact PBU|apply under;exact PMM|apply under;exact PBM|apply under;exact PMF|apply under;exact PBF|apply under;exact PMV|apply under;exact PBV|apply under;exact PMI|apply under;exact PBI|apply under;exact PMR2|apply under;exact PBR2|apply under;exact PMT2|apply under;exact PBT2|apply under;exact PMS2|apply under;exact PBS2|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_15 G Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (BS:derives G (Le S (capacity (Succ (lift_completion Q)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q) (S) (Succ (lift_completion Q)) U (Succ (lift_completion Q))))
 (BU:derives G (Le U (capacity (Succ (lift_completion Q)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_map Q) (O) (Succ (lift_offset Q)) M (Succ (lift_map Q))))
 (BM:derives G (Le M (capacity (Succ (lift_map Q)))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_append Q) (Zero) (Zero) F (Succ (lift_append Q))))
 (BF:derives G (Le F (capacity (Succ (lift_append Q)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (lift_target Q) (S) (Succ (lift_completion Q)) V (Succ (lift_target Q))))
 (BV:derives G (Le V (capacity (Succ (lift_target Q)))))
 (MI:derives G (ArithmeticVariableEnvironmentProgram.model (lift_completion Q) (S) (Succ (lift_completion Q)) I (Succ (lift_completion Q))))
 (BI:derives G (Le I (capacity (Succ (lift_completion Q)))))
 (MR2:derives G (ArithmeticCheckerFacts.model (transport_syntax Q) R2 (Succ (transport_syntax Q))))
 (BR2:derives G (Le R2 (capacity (Succ (transport_syntax Q)))))
 (MT2:derives G (ArithmeticHereditaryFacts.model (transport_worker Q) (R2) (Succ (transport_syntax Q)) T2 (Succ (transport_worker Q))))
 (BT2:derives G (Le T2 (capacity (Succ (transport_worker Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;rewrite !successor_rename,!lift_offset_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite capacity_rename,successor_rename,lift_offset_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;rewrite !successor_rename,!lift_completion_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite capacity_rename,successor_rename,lift_completion_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;rewrite !successor_rename,!lift_completion_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite capacity_rename,successor_rename,lift_completion_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MM) as PMM;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMM;rewrite !successor_rename,!lift_map_rename,!lift_offset_rename in PMM.
 pose proof (renaming _ _ Datatypes.S BM) as PBM;cbn [rename_formula] in PBM;rewrite capacity_rename,successor_rename,lift_map_rename in PBM.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMF;rewrite !successor_rename,!lift_append_rename in PMF.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;rewrite capacity_rename,successor_rename,lift_append_rename in PBF.
 pose proof (renaming _ _ Datatypes.S MV) as PMV;rewrite ArithmeticHereditaryFacts.model_rename in PMV;rewrite !successor_rename,!lift_target_rename,!lift_completion_rename in PMV.
 pose proof (renaming _ _ Datatypes.S BV) as PBV;cbn [rename_formula] in PBV;rewrite capacity_rename,successor_rename,lift_target_rename in PBV.
 pose proof (renaming _ _ Datatypes.S MI) as PMI;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMI;rewrite !successor_rename,!lift_completion_rename in PMI.
 pose proof (renaming _ _ Datatypes.S BI) as PBI;cbn [rename_formula] in PBI;rewrite capacity_rename,successor_rename,lift_completion_rename in PBI.
 pose proof (renaming _ _ Datatypes.S MR2) as PMR2;rewrite ArithmeticCheckerFacts.model_rename in PMR2;rewrite !successor_rename,!transport_syntax_rename in PMR2.
 pose proof (renaming _ _ Datatypes.S BR2) as PBR2;cbn [rename_formula] in PBR2;rewrite capacity_rename,successor_rename,transport_syntax_rename in PBR2.
 pose proof (renaming _ _ Datatypes.S MT2) as PMT2;rewrite ArithmeticHereditaryFacts.model_rename in PMT2;rewrite !successor_rename,!transport_worker_rename,!transport_syntax_rename in PMT2.
 pose proof (renaming _ _ Datatypes.S BT2) as PBT2;cbn [rename_formula] in PBT2;rewrite capacity_rename,successor_rename,transport_worker_rename in PBT2.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (transport_completion Q) (Succ (transport_completion Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!transport_completion_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_16 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (shift_term M) (shift_term F) (shift_term V) (shift_term I) (shift_term R2) (shift_term T2) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|apply under;exact PMO|apply under;exact PBO|apply under;exact PMS|apply under;exact PBS|apply under;exact PMU|apply under;exact PBU|apply under;exact PMM|apply under;exact PBM|apply under;exact PMF|apply under;exact PBF|apply under;exact PMV|apply under;exact PBV|apply under;exact PMI|apply under;exact PBI|apply under;exact PMR2|apply under;exact PBR2|apply under;exact PMT2|apply under;exact PBT2|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_14 G Q R0 R1 H1 A1 T1 A O S U M F V I R2
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (BS:derives G (Le S (capacity (Succ (lift_completion Q)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q) (S) (Succ (lift_completion Q)) U (Succ (lift_completion Q))))
 (BU:derives G (Le U (capacity (Succ (lift_completion Q)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_map Q) (O) (Succ (lift_offset Q)) M (Succ (lift_map Q))))
 (BM:derives G (Le M (capacity (Succ (lift_map Q)))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_append Q) (Zero) (Zero) F (Succ (lift_append Q))))
 (BF:derives G (Le F (capacity (Succ (lift_append Q)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (lift_target Q) (S) (Succ (lift_completion Q)) V (Succ (lift_target Q))))
 (BV:derives G (Le V (capacity (Succ (lift_target Q)))))
 (MI:derives G (ArithmeticVariableEnvironmentProgram.model (lift_completion Q) (S) (Succ (lift_completion Q)) I (Succ (lift_completion Q))))
 (BI:derives G (Le I (capacity (Succ (lift_completion Q)))))
 (MR2:derives G (ArithmeticCheckerFacts.model (transport_syntax Q) R2 (Succ (transport_syntax Q))))
 (BR2:derives G (Le R2 (capacity (Succ (transport_syntax Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;rewrite !successor_rename,!lift_offset_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite capacity_rename,successor_rename,lift_offset_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;rewrite !successor_rename,!lift_completion_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite capacity_rename,successor_rename,lift_completion_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;rewrite !successor_rename,!lift_completion_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite capacity_rename,successor_rename,lift_completion_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MM) as PMM;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMM;rewrite !successor_rename,!lift_map_rename,!lift_offset_rename in PMM.
 pose proof (renaming _ _ Datatypes.S BM) as PBM;cbn [rename_formula] in PBM;rewrite capacity_rename,successor_rename,lift_map_rename in PBM.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMF;rewrite !successor_rename,!lift_append_rename in PMF.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;rewrite capacity_rename,successor_rename,lift_append_rename in PBF.
 pose proof (renaming _ _ Datatypes.S MV) as PMV;rewrite ArithmeticHereditaryFacts.model_rename in PMV;rewrite !successor_rename,!lift_target_rename,!lift_completion_rename in PMV.
 pose proof (renaming _ _ Datatypes.S BV) as PBV;cbn [rename_formula] in PBV;rewrite capacity_rename,successor_rename,lift_target_rename in PBV.
 pose proof (renaming _ _ Datatypes.S MI) as PMI;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMI;rewrite !successor_rename,!lift_completion_rename in PMI.
 pose proof (renaming _ _ Datatypes.S BI) as PBI;cbn [rename_formula] in PBI;rewrite capacity_rename,successor_rename,lift_completion_rename in PBI.
 pose proof (renaming _ _ Datatypes.S MR2) as PMR2;rewrite ArithmeticCheckerFacts.model_rename in PMR2;rewrite !successor_rename,!transport_syntax_rename in PMR2.
 pose proof (renaming _ _ Datatypes.S BR2) as PBR2;cbn [rename_formula] in PBR2;rewrite capacity_rename,successor_rename,transport_syntax_rename in PBR2.
 pose proof (ArithmeticHereditaryFacts.exists_model G (transport_worker Q) (R2) (Succ (transport_syntax Q)) (Succ (transport_worker Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!transport_worker_rename,!transport_syntax_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_15 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (shift_term M) (shift_term F) (shift_term V) (shift_term I) (shift_term R2) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|apply under;exact PMO|apply under;exact PBO|apply under;exact PMS|apply under;exact PBS|apply under;exact PMU|apply under;exact PBU|apply under;exact PMM|apply under;exact PBM|apply under;exact PMF|apply under;exact PBF|apply under;exact PMV|apply under;exact PBV|apply under;exact PMI|apply under;exact PBI|apply under;exact PMR2|apply under;exact PBR2|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_13 G Q R0 R1 H1 A1 T1 A O S U M F V I
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (BS:derives G (Le S (capacity (Succ (lift_completion Q)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q) (S) (Succ (lift_completion Q)) U (Succ (lift_completion Q))))
 (BU:derives G (Le U (capacity (Succ (lift_completion Q)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_map Q) (O) (Succ (lift_offset Q)) M (Succ (lift_map Q))))
 (BM:derives G (Le M (capacity (Succ (lift_map Q)))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_append Q) (Zero) (Zero) F (Succ (lift_append Q))))
 (BF:derives G (Le F (capacity (Succ (lift_append Q)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (lift_target Q) (S) (Succ (lift_completion Q)) V (Succ (lift_target Q))))
 (BV:derives G (Le V (capacity (Succ (lift_target Q)))))
 (MI:derives G (ArithmeticVariableEnvironmentProgram.model (lift_completion Q) (S) (Succ (lift_completion Q)) I (Succ (lift_completion Q))))
 (BI:derives G (Le I (capacity (Succ (lift_completion Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;rewrite !successor_rename,!lift_offset_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite capacity_rename,successor_rename,lift_offset_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;rewrite !successor_rename,!lift_completion_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite capacity_rename,successor_rename,lift_completion_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;rewrite !successor_rename,!lift_completion_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite capacity_rename,successor_rename,lift_completion_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MM) as PMM;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMM;rewrite !successor_rename,!lift_map_rename,!lift_offset_rename in PMM.
 pose proof (renaming _ _ Datatypes.S BM) as PBM;cbn [rename_formula] in PBM;rewrite capacity_rename,successor_rename,lift_map_rename in PBM.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMF;rewrite !successor_rename,!lift_append_rename in PMF.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;rewrite capacity_rename,successor_rename,lift_append_rename in PBF.
 pose proof (renaming _ _ Datatypes.S MV) as PMV;rewrite ArithmeticHereditaryFacts.model_rename in PMV;rewrite !successor_rename,!lift_target_rename,!lift_completion_rename in PMV.
 pose proof (renaming _ _ Datatypes.S BV) as PBV;cbn [rename_formula] in PBV;rewrite capacity_rename,successor_rename,lift_target_rename in PBV.
 pose proof (renaming _ _ Datatypes.S MI) as PMI;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMI;rewrite !successor_rename,!lift_completion_rename in PMI.
 pose proof (renaming _ _ Datatypes.S BI) as PBI;cbn [rename_formula] in PBI;rewrite capacity_rename,successor_rename,lift_completion_rename in PBI.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (transport_syntax Q) (Succ (transport_syntax Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!transport_syntax_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_14 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (shift_term M) (shift_term F) (shift_term V) (shift_term I) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|apply under;exact PMO|apply under;exact PBO|apply under;exact PMS|apply under;exact PBS|apply under;exact PMU|apply under;exact PBU|apply under;exact PMM|apply under;exact PBM|apply under;exact PMF|apply under;exact PBF|apply under;exact PMV|apply under;exact PBV|apply under;exact PMI|apply under;exact PBI|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_12 G Q R0 R1 H1 A1 T1 A O S U M F V
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (BS:derives G (Le S (capacity (Succ (lift_completion Q)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q) (S) (Succ (lift_completion Q)) U (Succ (lift_completion Q))))
 (BU:derives G (Le U (capacity (Succ (lift_completion Q)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_map Q) (O) (Succ (lift_offset Q)) M (Succ (lift_map Q))))
 (BM:derives G (Le M (capacity (Succ (lift_map Q)))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_append Q) (Zero) (Zero) F (Succ (lift_append Q))))
 (BF:derives G (Le F (capacity (Succ (lift_append Q)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (lift_target Q) (S) (Succ (lift_completion Q)) V (Succ (lift_target Q))))
 (BV:derives G (Le V (capacity (Succ (lift_target Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;rewrite !successor_rename,!lift_offset_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite capacity_rename,successor_rename,lift_offset_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;rewrite !successor_rename,!lift_completion_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite capacity_rename,successor_rename,lift_completion_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;rewrite !successor_rename,!lift_completion_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite capacity_rename,successor_rename,lift_completion_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MM) as PMM;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMM;rewrite !successor_rename,!lift_map_rename,!lift_offset_rename in PMM.
 pose proof (renaming _ _ Datatypes.S BM) as PBM;cbn [rename_formula] in PBM;rewrite capacity_rename,successor_rename,lift_map_rename in PBM.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMF;rewrite !successor_rename,!lift_append_rename in PMF.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;rewrite capacity_rename,successor_rename,lift_append_rename in PBF.
 pose proof (renaming _ _ Datatypes.S MV) as PMV;rewrite ArithmeticHereditaryFacts.model_rename in PMV;rewrite !successor_rename,!lift_target_rename,!lift_completion_rename in PMV.
 pose proof (renaming _ _ Datatypes.S BV) as PBV;cbn [rename_formula] in PBV;rewrite capacity_rename,successor_rename,lift_target_rename in PBV.
 pose proof (ArithmeticVariableEnvironmentProgram.exists_model G (lift_completion Q) (S) (Succ (lift_completion Q)) (Succ (lift_completion Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!lift_completion_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_13 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (shift_term M) (shift_term F) (shift_term V) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|apply under;exact PMO|apply under;exact PBO|apply under;exact PMS|apply under;exact PBS|apply under;exact PMU|apply under;exact PBU|apply under;exact PMM|apply under;exact PBM|apply under;exact PMF|apply under;exact PBF|apply under;exact PMV|apply under;exact PBV|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_11 G Q R0 R1 H1 A1 T1 A O S U M F
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (BS:derives G (Le S (capacity (Succ (lift_completion Q)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q) (S) (Succ (lift_completion Q)) U (Succ (lift_completion Q))))
 (BU:derives G (Le U (capacity (Succ (lift_completion Q)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_map Q) (O) (Succ (lift_offset Q)) M (Succ (lift_map Q))))
 (BM:derives G (Le M (capacity (Succ (lift_map Q)))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_append Q) (Zero) (Zero) F (Succ (lift_append Q))))
 (BF:derives G (Le F (capacity (Succ (lift_append Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;rewrite !successor_rename,!lift_offset_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite capacity_rename,successor_rename,lift_offset_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;rewrite !successor_rename,!lift_completion_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite capacity_rename,successor_rename,lift_completion_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;rewrite !successor_rename,!lift_completion_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite capacity_rename,successor_rename,lift_completion_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MM) as PMM;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMM;rewrite !successor_rename,!lift_map_rename,!lift_offset_rename in PMM.
 pose proof (renaming _ _ Datatypes.S BM) as PBM;cbn [rename_formula] in PBM;rewrite capacity_rename,successor_rename,lift_map_rename in PBM.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMF;rewrite !successor_rename,!lift_append_rename in PMF.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;rewrite capacity_rename,successor_rename,lift_append_rename in PBF.
 pose proof (ArithmeticHereditaryFacts.exists_model G (lift_target Q) (S) (Succ (lift_completion Q)) (Succ (lift_target Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!lift_target_rename,!lift_completion_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_12 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (shift_term M) (shift_term F) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|apply under;exact PMO|apply under;exact PBO|apply under;exact PMS|apply under;exact PBS|apply under;exact PMU|apply under;exact PBU|apply under;exact PMM|apply under;exact PBM|apply under;exact PMF|apply under;exact PBF|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_10 G Q R0 R1 H1 A1 T1 A O S U M
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (BS:derives G (Le S (capacity (Succ (lift_completion Q)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q) (S) (Succ (lift_completion Q)) U (Succ (lift_completion Q))))
 (BU:derives G (Le U (capacity (Succ (lift_completion Q)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_map Q) (O) (Succ (lift_offset Q)) M (Succ (lift_map Q))))
 (BM:derives G (Le M (capacity (Succ (lift_map Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;rewrite !successor_rename,!lift_offset_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite capacity_rename,successor_rename,lift_offset_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;rewrite !successor_rename,!lift_completion_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite capacity_rename,successor_rename,lift_completion_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;rewrite !successor_rename,!lift_completion_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite capacity_rename,successor_rename,lift_completion_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MM) as PMM;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMM;rewrite !successor_rename,!lift_map_rename,!lift_offset_rename in PMM.
 pose proof (renaming _ _ Datatypes.S BM) as PBM;cbn [rename_formula] in PBM;rewrite capacity_rename,successor_rename,lift_map_rename in PBM.
 pose proof (ArithmeticOffsetEnvironmentProgram.exists_model G (lift_append Q) (Zero) (Zero) (Succ (lift_append Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!lift_append_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_11 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (shift_term M) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|apply under;exact PMO|apply under;exact PBO|apply under;exact PMS|apply under;exact PBS|apply under;exact PMU|apply under;exact PBU|apply under;exact PMM|apply under;exact PBM|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_9 G Q R0 R1 H1 A1 T1 A O S U
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (BS:derives G (Le S (capacity (Succ (lift_completion Q)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q) (S) (Succ (lift_completion Q)) U (Succ (lift_completion Q))))
 (BU:derives G (Le U (capacity (Succ (lift_completion Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;rewrite !successor_rename,!lift_offset_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite capacity_rename,successor_rename,lift_offset_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;rewrite !successor_rename,!lift_completion_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite capacity_rename,successor_rename,lift_completion_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;rewrite !successor_rename,!lift_completion_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite capacity_rename,successor_rename,lift_completion_rename in PBU.
 pose proof (ArithmeticOffsetEnvironmentProgram.exists_model G (lift_map Q) (O) (Succ (lift_offset Q)) (Succ (lift_map Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!lift_map_rename,!lift_offset_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_10 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|apply under;exact PMO|apply under;exact PBO|apply under;exact PMS|apply under;exact PBS|apply under;exact PMU|apply under;exact PBU|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_8 G Q R0 R1 H1 A1 T1 A O S
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (BS:derives G (Le S (capacity (Succ (lift_completion Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;rewrite !successor_rename,!lift_offset_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite capacity_rename,successor_rename,lift_offset_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;rewrite !successor_rename,!lift_completion_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite capacity_rename,successor_rename,lift_completion_rename in PBS.
 pose proof (ArithmeticHereditaryFacts.exists_model G (lift_completion Q) (S) (Succ (lift_completion Q)) (Succ (lift_completion Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!lift_completion_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_9 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (shift_term O) (shift_term S) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|apply under;exact PMO|apply under;exact PBO|apply under;exact PMS|apply under;exact PBS|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_7 G Q R0 R1 H1 A1 T1 A O
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (BO:derives G (Le O (capacity (Succ (lift_offset Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;rewrite !successor_rename,!lift_offset_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite capacity_rename,successor_rename,lift_offset_rename in PBO.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (lift_completion Q) (Succ (lift_completion Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!lift_completion_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_8 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (shift_term O) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|apply under;exact PMO|apply under;exact PBO|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_6 G Q R0 R1 H1 A1 T1 A
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (BA:derives G (Le A (capacity (Succ (lift_offset Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;rewrite !successor_rename,!lift_offset_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite capacity_rename,successor_rename,lift_offset_rename in PBA.
 pose proof (ArithmeticOffsetShiftProgram.exists_model G (lift_offset Q) (A) (Succ (lift_offset Q)) (Succ (lift_offset Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!lift_offset_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_7 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (shift_term A) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|apply under;exact PMA|apply under;exact PBA|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_5 G Q R0 R1 H1 A1 T1
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (BT1:derives G (Le T1 (capacity (Succ (root_source Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (renaming _ _ Datatypes.S MT1) as PMT1;rewrite ArithmeticHereditaryFacts.model_rename in PMT1;rewrite !successor_rename,!root_source_rename,!root_base_rename in PMT1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;cbn [rename_formula] in PBT1;rewrite capacity_rename,successor_rename,root_source_rename in PBT1.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (lift_offset Q) (Succ (lift_offset Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!lift_offset_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_6 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (shift_term T1) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|apply under;exact PMT1|apply under;exact PBT1|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_4 G Q R0 R1 H1 A1
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (BA1:derives G (Le A1 (capacity (Succ (root_base Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (renaming _ _ Datatypes.S MA1) as PMA1;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PMA1;rewrite !successor_rename,!root_base_rename in PMA1.
 pose proof (renaming _ _ Datatypes.S BA1) as PBA1;cbn [rename_formula] in PBA1;rewrite capacity_rename,successor_rename,root_base_rename in PBA1.
 pose proof (ArithmeticHereditaryFacts.exists_model G (root_source Q) (R1) (Succ (root_base Q)) (Succ (root_source Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!root_source_rename,!root_base_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_5 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (shift_term A1) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|apply under;exact PMA1|apply under;exact PBA1|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_3 G Q R0 R1 H1
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (BH1:derives G (Le H1 (capacity (Succ (root_base Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S MH1) as PMH1;rewrite ArithmeticHereditaryFacts.model_rename in PMH1;rewrite !successor_rename,!root_base_rename in PMH1.
 pose proof (renaming _ _ Datatypes.S BH1) as PBH1;cbn [rename_formula] in PBH1;rewrite capacity_rename,successor_rename,root_base_rename in PBH1.
 pose proof (ArithmeticVariableEnvironmentProgram.exists_model G (root_base Q) (R1) (Succ (root_base Q)) (Succ (root_base Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!root_base_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_4 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (shift_term H1) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|apply under;exact PMH1|apply under;exact PBH1|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_2 G Q R0 R1
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (BR1:derives G (Le R1 (capacity (Succ (root_base Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S MR1) as PMR1;rewrite ArithmeticCheckerFacts.model_rename in PMR1;rewrite !successor_rename,!root_base_rename in PMR1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;cbn [rename_formula] in PBR1;rewrite capacity_rename,successor_rename,root_base_rename in PBR1.
 pose proof (ArithmeticHereditaryFacts.exists_model G (root_base Q) (R1) (Succ (root_base Q)) (Succ (root_base Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!root_base_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_3 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (shift_term R1) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|apply under;exact PMR1|apply under;exact PBR1|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_1 G Q R0
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (BR0:derives G (Le R0 (capacity (Succ (scope_limit Q)))))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S MR0) as PMR0;rewrite ArithmeticCheckerFacts.model_rename in PMR0;rewrite !successor_rename,!scope_limit_rename in PMR0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;cbn [rename_formula] in PBR0;rewrite capacity_rename,successor_rename,scope_limit_rename in PBR0.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (root_base Q) (Succ (root_base Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!root_base_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_2 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q) (shift_term R0) (Var 0));[apply under;exact PHQ|apply under;exact PMR0|apply under;exact PBR0|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_0 G Q
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
: derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (scope_limit Q) (Succ (scope_limit Q))) as HX;unfold BEx,shift_term in HX;rewrite capacity_rename,!successor_rename,!scope_limit_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_1 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Q)  (Var 0));[apply under;exact PHQ|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition construct G Q (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q)) : derives G (package Q).
Proof. exact (after_0 G Q HQ). Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (Imp (ArithmeticHereditaryNormalSetup.conditions (ArithmeticHereditaryNormalSetup.HereditaryNormalParameters (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))) (package (ArithmeticHereditaryNormalSetup.HereditaryNormalParameters (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))))))))))).
Proof. repeat apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticWorkerConstructionModels.
Print Assumptions ArithmeticWorkerConstructionModels.construct.
Print Assumptions ArithmeticWorkerConstructionModels.universal.
