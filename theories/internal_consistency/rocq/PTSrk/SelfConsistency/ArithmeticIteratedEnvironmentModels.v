(** All eight auxiliary models are constructed inside EA at fixed elementary bounds; only the original source models remain inputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentModelSyntax ArithmeticIteratedEnvironmentModelConditions ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticOffsetShiftProgram ArithmeticOffsetEnvironmentProgram ArithmeticVariableEnvironmentProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendShiftSyntax.
Module ArithmeticIteratedEnvironmentModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds.ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentModelSyntax.ArithmeticIteratedEnvironmentModelSyntax ArithmeticIteratedEnvironmentModelConditions.ArithmeticIteratedEnvironmentModelConditions.
Lemma successor_rename f t : rename_term f (Succ t)=Succ (rename_term f t).
Proof. reflexivity. Qed.
Lemma capacity_rename f t : rename_term f (capacity t)=capacity (rename_term f t).
Proof. reflexivity. Qed.
Ltac normalize_bound H := unfold shift_term in H;
 rewrite ?capacity_rename,?successor_rename,?target_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?offset_limit_rename in H.
Definition after_8 G B W R T A O S U M F V I
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (MA:derives G (ArithmeticCheckerFacts.model (offset_limit B) A (Succ (offset_limit B))))
 (BA:derives G (Le A (capacity (Succ (offset_limit B)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (offset_limit B) A (Succ (offset_limit B)) O (Succ (offset_limit B))))
 (BO:derives G (Le O (capacity (Succ (offset_limit B)))))
 (MS:derives G (ArithmeticCheckerFacts.model (completion_limit B W) S (Succ (completion_limit B W))))
 (BS:derives G (Le S (capacity (Succ (completion_limit B W)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (completion_limit B W) S (Succ (completion_limit B W)) U (Succ (completion_limit B W))))
 (BU:derives G (Le U (capacity (Succ (completion_limit B W)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (map_limit B W) O (Succ (offset_limit B)) M (Succ (map_limit B W))))
 (BM:derives G (Le M (capacity (Succ (map_limit B W)))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (append_limit B W) Zero Zero F (Succ (append_limit B W))))
 (BF:derives G (Le F (capacity (Succ (append_limit B W)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (target_limit B W) S (Succ (completion_limit B W)) V (Succ (target_limit B W))))
 (BV:derives G (Le V (capacity (Succ (target_limit B W)))))
 (MI:derives G (ArithmeticVariableEnvironmentProgram.model (completion_limit B W) S (Succ (completion_limit B W)) I (Succ (completion_limit B W))))
 (BI:derives G (Le I (capacity (Succ (completion_limit B W)))))
: derives G (package B W R T).
Proof.
 eapply introduce.
 - eapply transitive;[exact BA|apply capacity_monotone].
   eapply transitive;[apply ArithmeticIteratedEnvironmentBounds.offset_cover|apply completion_cover].
 - eapply transitive;[exact BO|apply capacity_monotone].
   eapply transitive;[apply ArithmeticIteratedEnvironmentBounds.offset_cover|apply completion_cover].
 - eapply transitive;[exact BS|apply capacity_monotone].
   apply completion_cover.
 - eapply transitive;[exact BU|apply capacity_monotone].
   apply completion_cover.
 - eapply transitive;[exact BM|apply capacity_monotone].
   eapply transitive;[apply ArithmeticIteratedEnvironmentBounds.map_cover|apply completion_cover].
 - eapply transitive;[exact BF|apply capacity_monotone].
   apply ArithmeticIteratedEnvironmentBounds.append_cover.
 - exact BV.
 - eapply transitive;[exact BI|apply capacity_monotone].
   apply completion_cover.
 - apply from_models;assumption.
Defined.
Definition after_7 G B W R T A O S U M F V
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (MA:derives G (ArithmeticCheckerFacts.model (offset_limit B) A (Succ (offset_limit B))))
 (BA:derives G (Le A (capacity (Succ (offset_limit B)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (offset_limit B) A (Succ (offset_limit B)) O (Succ (offset_limit B))))
 (BO:derives G (Le O (capacity (Succ (offset_limit B)))))
 (MS:derives G (ArithmeticCheckerFacts.model (completion_limit B W) S (Succ (completion_limit B W))))
 (BS:derives G (Le S (capacity (Succ (completion_limit B W)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (completion_limit B W) S (Succ (completion_limit B W)) U (Succ (completion_limit B W))))
 (BU:derives G (Le U (capacity (Succ (completion_limit B W)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (map_limit B W) O (Succ (offset_limit B)) M (Succ (map_limit B W))))
 (BM:derives G (Le M (capacity (Succ (map_limit B W)))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (append_limit B W) Zero Zero F (Succ (append_limit B W))))
 (BF:derives G (Le F (capacity (Succ (append_limit B W)))))
 (MV:derives G (ArithmeticHereditaryFacts.model (target_limit B W) S (Succ (completion_limit B W)) V (Succ (target_limit B W))))
 (BV:derives G (Le V (capacity (Succ (target_limit B W)))))
: derives G (package B W R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [capacity rename_formula rename_term] in PMR;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [capacity rename_formula rename_term] in PMT;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;cbn [capacity rename_formula rename_term] in PMA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [capacity rename_formula rename_term] in PBA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;cbn [capacity rename_formula rename_term] in PMO;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [capacity rename_formula rename_term] in PBO;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;cbn [capacity rename_formula rename_term] in PMS;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [capacity rename_formula rename_term] in PBS;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;cbn [capacity rename_formula rename_term] in PMU;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [capacity rename_formula rename_term] in PBU;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MM) as PMM;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMM;cbn [capacity rename_formula rename_term] in PMM;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMM.
 pose proof (renaming _ _ Datatypes.S BM) as PBM;cbn [capacity rename_formula rename_term] in PBM;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBM.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMF;cbn [capacity rename_formula rename_term] in PMF;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMF.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [capacity rename_formula rename_term] in PBF;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBF.
 pose proof (renaming _ _ Datatypes.S MV) as PMV;rewrite ArithmeticHereditaryFacts.model_rename in PMV;cbn [capacity rename_formula rename_term] in PMV;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMV.
 pose proof (renaming _ _ Datatypes.S BV) as PBV;cbn [capacity rename_formula rename_term] in PBV;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBV.
 pose proof (ArithmeticVariableEnvironmentProgram.exists_model G (completion_limit B W) S (Succ (completion_limit B W)) (Succ (completion_limit B W))) as EXMODEL.
 unfold BEx in EXMODEL;normalize_bound EXMODEL.
 eapply ex_elim;[exact EXMODEL|].
 unfold shift_formula;rewrite package_rename.
 match goal with |- derives (?H :: ?C) _ =>
  pose proof (and_right (H::C) _ _ (here C H)) as NEWMODEL;
  pose proof (and_left (H::C) _ _ (here C H)) as NEWBOUND end.

 eapply (after_8 _ (shift_term B) (shift_term W) (shift_term R) (shift_term T) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (shift_term M) (shift_term F) (shift_term V) (Var 0)).
 - apply under;exact PMR.
 - apply under;exact PMT.
 - apply under;exact PMA.
 - apply under;exact PBA.
 - apply under;exact PMO.
 - apply under;exact PBO.
 - apply under;exact PMS.
 - apply under;exact PBS.
 - apply under;exact PMU.
 - apply under;exact PBU.
 - apply under;exact PMM.
 - apply under;exact PBM.
 - apply under;exact PMF.
 - apply under;exact PBF.
 - apply under;exact PMV.
 - apply under;exact PBV.
 - exact NEWMODEL.
 - exact NEWBOUND.

Defined.
Definition after_6 G B W R T A O S U M F
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (MA:derives G (ArithmeticCheckerFacts.model (offset_limit B) A (Succ (offset_limit B))))
 (BA:derives G (Le A (capacity (Succ (offset_limit B)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (offset_limit B) A (Succ (offset_limit B)) O (Succ (offset_limit B))))
 (BO:derives G (Le O (capacity (Succ (offset_limit B)))))
 (MS:derives G (ArithmeticCheckerFacts.model (completion_limit B W) S (Succ (completion_limit B W))))
 (BS:derives G (Le S (capacity (Succ (completion_limit B W)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (completion_limit B W) S (Succ (completion_limit B W)) U (Succ (completion_limit B W))))
 (BU:derives G (Le U (capacity (Succ (completion_limit B W)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (map_limit B W) O (Succ (offset_limit B)) M (Succ (map_limit B W))))
 (BM:derives G (Le M (capacity (Succ (map_limit B W)))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (append_limit B W) Zero Zero F (Succ (append_limit B W))))
 (BF:derives G (Le F (capacity (Succ (append_limit B W)))))
: derives G (package B W R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [capacity rename_formula rename_term] in PMR;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [capacity rename_formula rename_term] in PMT;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;cbn [capacity rename_formula rename_term] in PMA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [capacity rename_formula rename_term] in PBA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;cbn [capacity rename_formula rename_term] in PMO;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [capacity rename_formula rename_term] in PBO;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;cbn [capacity rename_formula rename_term] in PMS;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [capacity rename_formula rename_term] in PBS;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;cbn [capacity rename_formula rename_term] in PMU;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [capacity rename_formula rename_term] in PBU;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MM) as PMM;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMM;cbn [capacity rename_formula rename_term] in PMM;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMM.
 pose proof (renaming _ _ Datatypes.S BM) as PBM;cbn [capacity rename_formula rename_term] in PBM;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBM.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMF;cbn [capacity rename_formula rename_term] in PMF;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMF.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [capacity rename_formula rename_term] in PBF;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBF.
 pose proof (ArithmeticHereditaryFacts.exists_model G (target_limit B W) S (Succ (completion_limit B W)) (Succ (target_limit B W))) as EXMODEL.
 unfold BEx in EXMODEL;normalize_bound EXMODEL.
 eapply ex_elim;[exact EXMODEL|].
 unfold shift_formula;rewrite package_rename.
 match goal with |- derives (?H :: ?C) _ =>
  pose proof (and_right (H::C) _ _ (here C H)) as NEWMODEL;
  pose proof (and_left (H::C) _ _ (here C H)) as NEWBOUND end.

 eapply (after_7 _ (shift_term B) (shift_term W) (shift_term R) (shift_term T) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (shift_term M) (shift_term F) (Var 0)).
 - apply under;exact PMR.
 - apply under;exact PMT.
 - apply under;exact PMA.
 - apply under;exact PBA.
 - apply under;exact PMO.
 - apply under;exact PBO.
 - apply under;exact PMS.
 - apply under;exact PBS.
 - apply under;exact PMU.
 - apply under;exact PBU.
 - apply under;exact PMM.
 - apply under;exact PBM.
 - apply under;exact PMF.
 - apply under;exact PBF.
 - exact NEWMODEL.
 - exact NEWBOUND.

Defined.
Definition after_5 G B W R T A O S U M
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (MA:derives G (ArithmeticCheckerFacts.model (offset_limit B) A (Succ (offset_limit B))))
 (BA:derives G (Le A (capacity (Succ (offset_limit B)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (offset_limit B) A (Succ (offset_limit B)) O (Succ (offset_limit B))))
 (BO:derives G (Le O (capacity (Succ (offset_limit B)))))
 (MS:derives G (ArithmeticCheckerFacts.model (completion_limit B W) S (Succ (completion_limit B W))))
 (BS:derives G (Le S (capacity (Succ (completion_limit B W)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (completion_limit B W) S (Succ (completion_limit B W)) U (Succ (completion_limit B W))))
 (BU:derives G (Le U (capacity (Succ (completion_limit B W)))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (map_limit B W) O (Succ (offset_limit B)) M (Succ (map_limit B W))))
 (BM:derives G (Le M (capacity (Succ (map_limit B W)))))
: derives G (package B W R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [capacity rename_formula rename_term] in PMR;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [capacity rename_formula rename_term] in PMT;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;cbn [capacity rename_formula rename_term] in PMA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [capacity rename_formula rename_term] in PBA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;cbn [capacity rename_formula rename_term] in PMO;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [capacity rename_formula rename_term] in PBO;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;cbn [capacity rename_formula rename_term] in PMS;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [capacity rename_formula rename_term] in PBS;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;cbn [capacity rename_formula rename_term] in PMU;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [capacity rename_formula rename_term] in PBU;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MM) as PMM;rewrite ArithmeticOffsetEnvironmentProgram.model_rename in PMM;cbn [capacity rename_formula rename_term] in PMM;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMM.
 pose proof (renaming _ _ Datatypes.S BM) as PBM;cbn [capacity rename_formula rename_term] in PBM;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBM.
 pose proof (ArithmeticOffsetEnvironmentProgram.exists_model G (append_limit B W) Zero Zero (Succ (append_limit B W))) as EXMODEL.
 unfold BEx in EXMODEL;normalize_bound EXMODEL.
 eapply ex_elim;[exact EXMODEL|].
 unfold shift_formula;rewrite package_rename.
 match goal with |- derives (?H :: ?C) _ =>
  pose proof (and_right (H::C) _ _ (here C H)) as NEWMODEL;
  pose proof (and_left (H::C) _ _ (here C H)) as NEWBOUND end.

 eapply (after_6 _ (shift_term B) (shift_term W) (shift_term R) (shift_term T) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (shift_term M) (Var 0)).
 - apply under;exact PMR.
 - apply under;exact PMT.
 - apply under;exact PMA.
 - apply under;exact PBA.
 - apply under;exact PMO.
 - apply under;exact PBO.
 - apply under;exact PMS.
 - apply under;exact PBS.
 - apply under;exact PMU.
 - apply under;exact PBU.
 - apply under;exact PMM.
 - apply under;exact PBM.
 - exact NEWMODEL.
 - exact NEWBOUND.

Defined.
Definition after_4 G B W R T A O S U
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (MA:derives G (ArithmeticCheckerFacts.model (offset_limit B) A (Succ (offset_limit B))))
 (BA:derives G (Le A (capacity (Succ (offset_limit B)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (offset_limit B) A (Succ (offset_limit B)) O (Succ (offset_limit B))))
 (BO:derives G (Le O (capacity (Succ (offset_limit B)))))
 (MS:derives G (ArithmeticCheckerFacts.model (completion_limit B W) S (Succ (completion_limit B W))))
 (BS:derives G (Le S (capacity (Succ (completion_limit B W)))))
 (MU:derives G (ArithmeticHereditaryFacts.model (completion_limit B W) S (Succ (completion_limit B W)) U (Succ (completion_limit B W))))
 (BU:derives G (Le U (capacity (Succ (completion_limit B W)))))
: derives G (package B W R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [capacity rename_formula rename_term] in PMR;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [capacity rename_formula rename_term] in PMT;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;cbn [capacity rename_formula rename_term] in PMA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [capacity rename_formula rename_term] in PBA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;cbn [capacity rename_formula rename_term] in PMO;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [capacity rename_formula rename_term] in PBO;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;cbn [capacity rename_formula rename_term] in PMS;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [capacity rename_formula rename_term] in PBS;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;cbn [capacity rename_formula rename_term] in PMU;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [capacity rename_formula rename_term] in PBU;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBU.
 pose proof (ArithmeticOffsetEnvironmentProgram.exists_model G (map_limit B W) O (Succ (offset_limit B)) (Succ (map_limit B W))) as EXMODEL.
 unfold BEx in EXMODEL;normalize_bound EXMODEL.
 eapply ex_elim;[exact EXMODEL|].
 unfold shift_formula;rewrite package_rename.
 match goal with |- derives (?H :: ?C) _ =>
  pose proof (and_right (H::C) _ _ (here C H)) as NEWMODEL;
  pose proof (and_left (H::C) _ _ (here C H)) as NEWBOUND end.

 eapply (after_5 _ (shift_term B) (shift_term W) (shift_term R) (shift_term T) (shift_term A) (shift_term O) (shift_term S) (shift_term U) (Var 0)).
 - apply under;exact PMR.
 - apply under;exact PMT.
 - apply under;exact PMA.
 - apply under;exact PBA.
 - apply under;exact PMO.
 - apply under;exact PBO.
 - apply under;exact PMS.
 - apply under;exact PBS.
 - apply under;exact PMU.
 - apply under;exact PBU.
 - exact NEWMODEL.
 - exact NEWBOUND.

Defined.
Definition after_3 G B W R T A O S
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (MA:derives G (ArithmeticCheckerFacts.model (offset_limit B) A (Succ (offset_limit B))))
 (BA:derives G (Le A (capacity (Succ (offset_limit B)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (offset_limit B) A (Succ (offset_limit B)) O (Succ (offset_limit B))))
 (BO:derives G (Le O (capacity (Succ (offset_limit B)))))
 (MS:derives G (ArithmeticCheckerFacts.model (completion_limit B W) S (Succ (completion_limit B W))))
 (BS:derives G (Le S (capacity (Succ (completion_limit B W)))))
: derives G (package B W R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [capacity rename_formula rename_term] in PMR;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [capacity rename_formula rename_term] in PMT;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;cbn [capacity rename_formula rename_term] in PMA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [capacity rename_formula rename_term] in PBA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;cbn [capacity rename_formula rename_term] in PMO;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [capacity rename_formula rename_term] in PBO;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBO.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;cbn [capacity rename_formula rename_term] in PMS;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [capacity rename_formula rename_term] in PBS;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBS.
 pose proof (ArithmeticHereditaryFacts.exists_model G (completion_limit B W) S (Succ (completion_limit B W)) (Succ (completion_limit B W))) as EXMODEL.
 unfold BEx in EXMODEL;normalize_bound EXMODEL.
 eapply ex_elim;[exact EXMODEL|].
 unfold shift_formula;rewrite package_rename.
 match goal with |- derives (?H :: ?C) _ =>
  pose proof (and_right (H::C) _ _ (here C H)) as NEWMODEL;
  pose proof (and_left (H::C) _ _ (here C H)) as NEWBOUND end.

 eapply (after_4 _ (shift_term B) (shift_term W) (shift_term R) (shift_term T) (shift_term A) (shift_term O) (shift_term S) (Var 0)).
 - apply under;exact PMR.
 - apply under;exact PMT.
 - apply under;exact PMA.
 - apply under;exact PBA.
 - apply under;exact PMO.
 - apply under;exact PBO.
 - apply under;exact PMS.
 - apply under;exact PBS.
 - exact NEWMODEL.
 - exact NEWBOUND.

Defined.
Definition after_2 G B W R T A O
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (MA:derives G (ArithmeticCheckerFacts.model (offset_limit B) A (Succ (offset_limit B))))
 (BA:derives G (Le A (capacity (Succ (offset_limit B)))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (offset_limit B) A (Succ (offset_limit B)) O (Succ (offset_limit B))))
 (BO:derives G (Le O (capacity (Succ (offset_limit B)))))
: derives G (package B W R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [capacity rename_formula rename_term] in PMR;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [capacity rename_formula rename_term] in PMT;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;cbn [capacity rename_formula rename_term] in PMA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [capacity rename_formula rename_term] in PBA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBA.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticOffsetShiftProgram.model_rename in PMO;cbn [capacity rename_formula rename_term] in PMO;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [capacity rename_formula rename_term] in PBO;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBO.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (completion_limit B W) (Succ (completion_limit B W))) as EXMODEL.
 unfold BEx in EXMODEL;normalize_bound EXMODEL.
 eapply ex_elim;[exact EXMODEL|].
 unfold shift_formula;rewrite package_rename.
 match goal with |- derives (?H :: ?C) _ =>
  pose proof (and_right (H::C) _ _ (here C H)) as NEWMODEL;
  pose proof (and_left (H::C) _ _ (here C H)) as NEWBOUND end.

 eapply (after_3 _ (shift_term B) (shift_term W) (shift_term R) (shift_term T) (shift_term A) (shift_term O) (Var 0)).
 - apply under;exact PMR.
 - apply under;exact PMT.
 - apply under;exact PMA.
 - apply under;exact PBA.
 - apply under;exact PMO.
 - apply under;exact PBO.
 - exact NEWMODEL.
 - exact NEWBOUND.

Defined.
Definition after_1 G B W R T A
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (MA:derives G (ArithmeticCheckerFacts.model (offset_limit B) A (Succ (offset_limit B))))
 (BA:derives G (Le A (capacity (Succ (offset_limit B)))))
: derives G (package B W R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [capacity rename_formula rename_term] in PMR;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [capacity rename_formula rename_term] in PMT;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticCheckerFacts.model_rename in PMA;cbn [capacity rename_formula rename_term] in PMA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [capacity rename_formula rename_term] in PBA;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PBA.
 pose proof (ArithmeticOffsetShiftProgram.exists_model G (offset_limit B) A (Succ (offset_limit B)) (Succ (offset_limit B))) as EXMODEL.
 unfold BEx in EXMODEL;normalize_bound EXMODEL.
 eapply ex_elim;[exact EXMODEL|].
 unfold shift_formula;rewrite package_rename.
 match goal with |- derives (?H :: ?C) _ =>
  pose proof (and_right (H::C) _ _ (here C H)) as NEWMODEL;
  pose proof (and_left (H::C) _ _ (here C H)) as NEWBOUND end.

 eapply (after_2 _ (shift_term B) (shift_term W) (shift_term R) (shift_term T) (shift_term A) (Var 0)).
 - apply under;exact PMR.
 - apply under;exact PMT.
 - apply under;exact PMA.
 - apply under;exact PBA.
 - exact NEWMODEL.
 - exact NEWBOUND.

Defined.
Definition after_0 G B W R T
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
: derives G (package B W R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [capacity rename_formula rename_term] in PMR;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [capacity rename_formula rename_term] in PMT;rewrite ?offset_limit_rename,?completion_limit_rename,?map_limit_rename,?append_limit_rename,?target_limit_rename in PMT.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (offset_limit B) (Succ (offset_limit B))) as EXMODEL.
 unfold BEx in EXMODEL;normalize_bound EXMODEL.
 eapply ex_elim;[exact EXMODEL|].
 unfold shift_formula;rewrite package_rename.
 match goal with |- derives (?H :: ?C) _ =>
  pose proof (and_right (H::C) _ _ (here C H)) as NEWMODEL;
  pose proof (and_left (H::C) _ _ (here C H)) as NEWBOUND end.

 eapply (after_1 _ (shift_term B) (shift_term W) (shift_term R) (shift_term T) (Var 0)).
 - apply under;exact PMR.
 - apply under;exact PMT.
 - exact NEWMODEL.
 - exact NEWBOUND.

Defined.
Definition construct G B W R T (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
: derives G (package B W R T).
Proof. apply after_0;assumption. Defined.
Definition universal : derives [] (All (All (All (All (Imp (ArithmeticCheckerFacts.model (Var 3) (Var 1) (Succ (Var 3)))
 (Imp (ArithmeticHereditaryFacts.model (Var 2) (Var 1) (Succ (Var 3)) (Var 0) (Succ (Var 2))) (package (Var 3) (Var 2) (Var 1) (Var 0)))))))).
Proof. repeat apply all_intro;repeat apply imp_intro;apply construct;[apply under,here|apply here]. Defined.

End ArithmeticIteratedEnvironmentModels.
Print Assumptions ArithmeticIteratedEnvironmentModels.construct.
Print Assumptions ArithmeticIteratedEnvironmentModels.universal.
