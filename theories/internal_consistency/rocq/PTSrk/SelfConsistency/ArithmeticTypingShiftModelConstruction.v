(** EA constructs the nine auxiliary models at acyclic elementary bounds.
    Original source models are supplied; no successful transport is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticNormalizedModelExistence ArithmeticTypingShiftModelLimits ArithmeticTypingShiftModelSyntax ArithmeticIteratedEnvironmentBounds ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticInsertionBaseSyntax ArithmeticContextInsertionSyntax.
Module ArithmeticTypingShiftModelConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticTypingShiftModelLimits.ArithmeticTypingShiftModelLimits ArithmeticTypingShiftModelSyntax.ArithmeticTypingShiftModelSyntax.
Lemma successor_rename f t : rename_term f (Succ t)=Succ (rename_term f t). Proof. reflexivity. Qed.
Ltac normalize_limits H := rewrite ?capacity_rename,?successor_rename,?scope_limit_rename,?replacement_limit_rename,?lookup_limit_rename,?shift_limit_rename,?context_limit_rename,?output_limit_rename,?typing_limit_rename in H.
Definition after_9 G B R T S P L H C O A F I
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model (scope_limit B) S (Succ (scope_limit B))))
 (BS:derives G (Le S (capacity (Succ (scope_limit B)))))
 (MP:derives G (ArithmeticCheckerFacts.model (replacement_limit B) P (Succ (replacement_limit B))))
 (BP:derives G (Le P (capacity (Succ (replacement_limit B)))))
 (ML:derives G (ArithmeticCheckerFacts.model (lookup_limit B) L (Succ (lookup_limit B))))
 (BL:derives G (Le L (capacity (Succ (lookup_limit B)))))
 (MH:derives G (ArithmeticCheckerFacts.model (shift_limit B) H (Succ (shift_limit B))))
 (BH:derives G (Le H (capacity (Succ (shift_limit B)))))
 (MC:derives G (ArithmeticCheckerFacts.model (context_limit B) C (Succ (context_limit B))))
 (BC:derives G (Le C (capacity (Succ (context_limit B)))))
 (MO:derives G (ArithmeticCheckerFacts.model (output_limit B) O (Succ (output_limit B))))
 (BO:derives G (Le O (capacity (Succ (output_limit B)))))
 (MA:derives G (ArithmeticNormalizedFacts.model (typing_limit B) O (Succ (output_limit B)) A (Succ (typing_limit B))))
 (BA:derives G (Le A (capacity (Succ (typing_limit B)))))
 (MF:derives G (ArithmeticInsertionBaseSyntax.table (replacement_limit B) (context_limit B) C (typing_limit B) A F))
 (BF:derives G (Le F (capacity (Succ (typing_limit B)))))
 (MI:derives G (ArithmeticContextInsertionSyntax.model (context_limit B) H (Succ (shift_limit B)) F (Succ (typing_limit B)) I (Succ (context_limit B))))
 (BI:derives G (Le I (capacity (Succ (context_limit B)))))
: derives G (package B R T).
Proof.
 eapply introduce.
 - eapply transitive;[exact BS|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BP|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BL|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BH|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BC|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BO|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BA|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BF|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - eapply transitive;[exact BI|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - apply ready;assumption.
Defined.
Definition after_8 G B R T S P L H C O A F
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model (scope_limit B) S (Succ (scope_limit B))))
 (BS:derives G (Le S (capacity (Succ (scope_limit B)))))
 (MP:derives G (ArithmeticCheckerFacts.model (replacement_limit B) P (Succ (replacement_limit B))))
 (BP:derives G (Le P (capacity (Succ (replacement_limit B)))))
 (ML:derives G (ArithmeticCheckerFacts.model (lookup_limit B) L (Succ (lookup_limit B))))
 (BL:derives G (Le L (capacity (Succ (lookup_limit B)))))
 (MH:derives G (ArithmeticCheckerFacts.model (shift_limit B) H (Succ (shift_limit B))))
 (BH:derives G (Le H (capacity (Succ (shift_limit B)))))
 (MC:derives G (ArithmeticCheckerFacts.model (context_limit B) C (Succ (context_limit B))))
 (BC:derives G (Le C (capacity (Succ (context_limit B)))))
 (MO:derives G (ArithmeticCheckerFacts.model (output_limit B) O (Succ (output_limit B))))
 (BO:derives G (Le O (capacity (Succ (output_limit B)))))
 (MA:derives G (ArithmeticNormalizedFacts.model (typing_limit B) O (Succ (output_limit B)) A (Succ (typing_limit B))))
 (BA:derives G (Le A (capacity (Succ (typing_limit B)))))
 (MF:derives G (ArithmeticInsertionBaseSyntax.table (replacement_limit B) (context_limit B) C (typing_limit B) A F))
 (BF:derives G (Le F (capacity (Succ (typing_limit B)))))
: derives G (package B R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;normalize_limits PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;normalize_limits PBS.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite ArithmeticCheckerFacts.model_rename in PMP;normalize_limits PMP.
 pose proof (renaming _ _ Datatypes.S BP) as PBP;cbn [rename_formula] in PBP;normalize_limits PBP.
 pose proof (renaming _ _ Datatypes.S ML) as PML;rewrite ArithmeticCheckerFacts.model_rename in PML;normalize_limits PML.
 pose proof (renaming _ _ Datatypes.S BL) as PBL;cbn [rename_formula] in PBL;normalize_limits PBL.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticCheckerFacts.model_rename in PMH;normalize_limits PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;normalize_limits PBH.
 pose proof (renaming _ _ Datatypes.S MC) as PMC;rewrite ArithmeticCheckerFacts.model_rename in PMC;normalize_limits PMC.
 pose proof (renaming _ _ Datatypes.S BC) as PBC;cbn [rename_formula] in PBC;normalize_limits PBC.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticCheckerFacts.model_rename in PMO;normalize_limits PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;normalize_limits PBO.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticNormalizedFacts.model_rename in PMA;normalize_limits PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;normalize_limits PBA.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticInsertionBaseSyntax.table_rename in PMF;normalize_limits PMF.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;normalize_limits PBF.
 pose proof (ArithmeticContextInsertionSyntax.exists_model G (context_limit B) H (Succ (shift_limit B)) F (Succ (typing_limit B)) (Succ (context_limit B))) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_9 _ (shift_term B) (shift_term R) (shift_term T) (shift_term S) (shift_term P) (shift_term L) (shift_term H) (shift_term C) (shift_term O) (shift_term A) (shift_term F) (Var 0));[relax PMR|relax PMT|relax PMS|relax PBS|relax PMP|relax PBP|relax PML|relax PBL|relax PMH|relax PBH|relax PMC|relax PBC|relax PMO|relax PBO|relax PMA|relax PBA|relax PMF|relax PBF|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_7 G B R T S P L H C O A
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model (scope_limit B) S (Succ (scope_limit B))))
 (BS:derives G (Le S (capacity (Succ (scope_limit B)))))
 (MP:derives G (ArithmeticCheckerFacts.model (replacement_limit B) P (Succ (replacement_limit B))))
 (BP:derives G (Le P (capacity (Succ (replacement_limit B)))))
 (ML:derives G (ArithmeticCheckerFacts.model (lookup_limit B) L (Succ (lookup_limit B))))
 (BL:derives G (Le L (capacity (Succ (lookup_limit B)))))
 (MH:derives G (ArithmeticCheckerFacts.model (shift_limit B) H (Succ (shift_limit B))))
 (BH:derives G (Le H (capacity (Succ (shift_limit B)))))
 (MC:derives G (ArithmeticCheckerFacts.model (context_limit B) C (Succ (context_limit B))))
 (BC:derives G (Le C (capacity (Succ (context_limit B)))))
 (MO:derives G (ArithmeticCheckerFacts.model (output_limit B) O (Succ (output_limit B))))
 (BO:derives G (Le O (capacity (Succ (output_limit B)))))
 (MA:derives G (ArithmeticNormalizedFacts.model (typing_limit B) O (Succ (output_limit B)) A (Succ (typing_limit B))))
 (BA:derives G (Le A (capacity (Succ (typing_limit B)))))
: derives G (package B R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;normalize_limits PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;normalize_limits PBS.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite ArithmeticCheckerFacts.model_rename in PMP;normalize_limits PMP.
 pose proof (renaming _ _ Datatypes.S BP) as PBP;cbn [rename_formula] in PBP;normalize_limits PBP.
 pose proof (renaming _ _ Datatypes.S ML) as PML;rewrite ArithmeticCheckerFacts.model_rename in PML;normalize_limits PML.
 pose proof (renaming _ _ Datatypes.S BL) as PBL;cbn [rename_formula] in PBL;normalize_limits PBL.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticCheckerFacts.model_rename in PMH;normalize_limits PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;normalize_limits PBH.
 pose proof (renaming _ _ Datatypes.S MC) as PMC;rewrite ArithmeticCheckerFacts.model_rename in PMC;normalize_limits PMC.
 pose proof (renaming _ _ Datatypes.S BC) as PBC;cbn [rename_formula] in PBC;normalize_limits PBC.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticCheckerFacts.model_rename in PMO;normalize_limits PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;normalize_limits PBO.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticNormalizedFacts.model_rename in PMA;normalize_limits PMA.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;normalize_limits PBA.
 pose proof (ArithmeticInsertionBaseSyntax.exists_table G (replacement_limit B) (context_limit B) C (typing_limit B) A) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_8 _ (shift_term B) (shift_term R) (shift_term T) (shift_term S) (shift_term P) (shift_term L) (shift_term H) (shift_term C) (shift_term O) (shift_term A) (Var 0));[relax PMR|relax PMT|relax PMS|relax PBS|relax PMP|relax PBP|relax PML|relax PBL|relax PMH|relax PBH|relax PMC|relax PBC|relax PMO|relax PBO|relax PMA|relax PBA|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_6 G B R T S P L H C O
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model (scope_limit B) S (Succ (scope_limit B))))
 (BS:derives G (Le S (capacity (Succ (scope_limit B)))))
 (MP:derives G (ArithmeticCheckerFacts.model (replacement_limit B) P (Succ (replacement_limit B))))
 (BP:derives G (Le P (capacity (Succ (replacement_limit B)))))
 (ML:derives G (ArithmeticCheckerFacts.model (lookup_limit B) L (Succ (lookup_limit B))))
 (BL:derives G (Le L (capacity (Succ (lookup_limit B)))))
 (MH:derives G (ArithmeticCheckerFacts.model (shift_limit B) H (Succ (shift_limit B))))
 (BH:derives G (Le H (capacity (Succ (shift_limit B)))))
 (MC:derives G (ArithmeticCheckerFacts.model (context_limit B) C (Succ (context_limit B))))
 (BC:derives G (Le C (capacity (Succ (context_limit B)))))
 (MO:derives G (ArithmeticCheckerFacts.model (output_limit B) O (Succ (output_limit B))))
 (BO:derives G (Le O (capacity (Succ (output_limit B)))))
: derives G (package B R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;normalize_limits PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;normalize_limits PBS.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite ArithmeticCheckerFacts.model_rename in PMP;normalize_limits PMP.
 pose proof (renaming _ _ Datatypes.S BP) as PBP;cbn [rename_formula] in PBP;normalize_limits PBP.
 pose proof (renaming _ _ Datatypes.S ML) as PML;rewrite ArithmeticCheckerFacts.model_rename in PML;normalize_limits PML.
 pose proof (renaming _ _ Datatypes.S BL) as PBL;cbn [rename_formula] in PBL;normalize_limits PBL.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticCheckerFacts.model_rename in PMH;normalize_limits PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;normalize_limits PBH.
 pose proof (renaming _ _ Datatypes.S MC) as PMC;rewrite ArithmeticCheckerFacts.model_rename in PMC;normalize_limits PMC.
 pose proof (renaming _ _ Datatypes.S BC) as PBC;cbn [rename_formula] in PBC;normalize_limits PBC.
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite ArithmeticCheckerFacts.model_rename in PMO;normalize_limits PMO.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;normalize_limits PBO.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (typing_limit B) O (Succ (output_limit B)) (Succ (typing_limit B))) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_7 _ (shift_term B) (shift_term R) (shift_term T) (shift_term S) (shift_term P) (shift_term L) (shift_term H) (shift_term C) (shift_term O) (Var 0));[relax PMR|relax PMT|relax PMS|relax PBS|relax PMP|relax PBP|relax PML|relax PBL|relax PMH|relax PBH|relax PMC|relax PBC|relax PMO|relax PBO|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_5 G B R T S P L H C
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model (scope_limit B) S (Succ (scope_limit B))))
 (BS:derives G (Le S (capacity (Succ (scope_limit B)))))
 (MP:derives G (ArithmeticCheckerFacts.model (replacement_limit B) P (Succ (replacement_limit B))))
 (BP:derives G (Le P (capacity (Succ (replacement_limit B)))))
 (ML:derives G (ArithmeticCheckerFacts.model (lookup_limit B) L (Succ (lookup_limit B))))
 (BL:derives G (Le L (capacity (Succ (lookup_limit B)))))
 (MH:derives G (ArithmeticCheckerFacts.model (shift_limit B) H (Succ (shift_limit B))))
 (BH:derives G (Le H (capacity (Succ (shift_limit B)))))
 (MC:derives G (ArithmeticCheckerFacts.model (context_limit B) C (Succ (context_limit B))))
 (BC:derives G (Le C (capacity (Succ (context_limit B)))))
: derives G (package B R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;normalize_limits PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;normalize_limits PBS.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite ArithmeticCheckerFacts.model_rename in PMP;normalize_limits PMP.
 pose proof (renaming _ _ Datatypes.S BP) as PBP;cbn [rename_formula] in PBP;normalize_limits PBP.
 pose proof (renaming _ _ Datatypes.S ML) as PML;rewrite ArithmeticCheckerFacts.model_rename in PML;normalize_limits PML.
 pose proof (renaming _ _ Datatypes.S BL) as PBL;cbn [rename_formula] in PBL;normalize_limits PBL.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticCheckerFacts.model_rename in PMH;normalize_limits PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;normalize_limits PBH.
 pose proof (renaming _ _ Datatypes.S MC) as PMC;rewrite ArithmeticCheckerFacts.model_rename in PMC;normalize_limits PMC.
 pose proof (renaming _ _ Datatypes.S BC) as PBC;cbn [rename_formula] in PBC;normalize_limits PBC.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (output_limit B) (Succ (output_limit B))) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_6 _ (shift_term B) (shift_term R) (shift_term T) (shift_term S) (shift_term P) (shift_term L) (shift_term H) (shift_term C) (Var 0));[relax PMR|relax PMT|relax PMS|relax PBS|relax PMP|relax PBP|relax PML|relax PBL|relax PMH|relax PBH|relax PMC|relax PBC|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_4 G B R T S P L H
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model (scope_limit B) S (Succ (scope_limit B))))
 (BS:derives G (Le S (capacity (Succ (scope_limit B)))))
 (MP:derives G (ArithmeticCheckerFacts.model (replacement_limit B) P (Succ (replacement_limit B))))
 (BP:derives G (Le P (capacity (Succ (replacement_limit B)))))
 (ML:derives G (ArithmeticCheckerFacts.model (lookup_limit B) L (Succ (lookup_limit B))))
 (BL:derives G (Le L (capacity (Succ (lookup_limit B)))))
 (MH:derives G (ArithmeticCheckerFacts.model (shift_limit B) H (Succ (shift_limit B))))
 (BH:derives G (Le H (capacity (Succ (shift_limit B)))))
: derives G (package B R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;normalize_limits PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;normalize_limits PBS.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite ArithmeticCheckerFacts.model_rename in PMP;normalize_limits PMP.
 pose proof (renaming _ _ Datatypes.S BP) as PBP;cbn [rename_formula] in PBP;normalize_limits PBP.
 pose proof (renaming _ _ Datatypes.S ML) as PML;rewrite ArithmeticCheckerFacts.model_rename in PML;normalize_limits PML.
 pose proof (renaming _ _ Datatypes.S BL) as PBL;cbn [rename_formula] in PBL;normalize_limits PBL.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticCheckerFacts.model_rename in PMH;normalize_limits PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;normalize_limits PBH.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (context_limit B) (Succ (context_limit B))) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_5 _ (shift_term B) (shift_term R) (shift_term T) (shift_term S) (shift_term P) (shift_term L) (shift_term H) (Var 0));[relax PMR|relax PMT|relax PMS|relax PBS|relax PMP|relax PBP|relax PML|relax PBL|relax PMH|relax PBH|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_3 G B R T S P L
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model (scope_limit B) S (Succ (scope_limit B))))
 (BS:derives G (Le S (capacity (Succ (scope_limit B)))))
 (MP:derives G (ArithmeticCheckerFacts.model (replacement_limit B) P (Succ (replacement_limit B))))
 (BP:derives G (Le P (capacity (Succ (replacement_limit B)))))
 (ML:derives G (ArithmeticCheckerFacts.model (lookup_limit B) L (Succ (lookup_limit B))))
 (BL:derives G (Le L (capacity (Succ (lookup_limit B)))))
: derives G (package B R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;normalize_limits PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;normalize_limits PBS.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite ArithmeticCheckerFacts.model_rename in PMP;normalize_limits PMP.
 pose proof (renaming _ _ Datatypes.S BP) as PBP;cbn [rename_formula] in PBP;normalize_limits PBP.
 pose proof (renaming _ _ Datatypes.S ML) as PML;rewrite ArithmeticCheckerFacts.model_rename in PML;normalize_limits PML.
 pose proof (renaming _ _ Datatypes.S BL) as PBL;cbn [rename_formula] in PBL;normalize_limits PBL.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (shift_limit B) (Succ (shift_limit B))) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_4 _ (shift_term B) (shift_term R) (shift_term T) (shift_term S) (shift_term P) (shift_term L) (Var 0));[relax PMR|relax PMT|relax PMS|relax PBS|relax PMP|relax PBP|relax PML|relax PBL|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_2 G B R T S P
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model (scope_limit B) S (Succ (scope_limit B))))
 (BS:derives G (Le S (capacity (Succ (scope_limit B)))))
 (MP:derives G (ArithmeticCheckerFacts.model (replacement_limit B) P (Succ (replacement_limit B))))
 (BP:derives G (Le P (capacity (Succ (replacement_limit B)))))
: derives G (package B R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;normalize_limits PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;normalize_limits PBS.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite ArithmeticCheckerFacts.model_rename in PMP;normalize_limits PMP.
 pose proof (renaming _ _ Datatypes.S BP) as PBP;cbn [rename_formula] in PBP;normalize_limits PBP.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (lookup_limit B) (Succ (lookup_limit B))) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_3 _ (shift_term B) (shift_term R) (shift_term T) (shift_term S) (shift_term P) (Var 0));[relax PMR|relax PMT|relax PMS|relax PBS|relax PMP|relax PBP|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_1 G B R T S
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model (scope_limit B) S (Succ (scope_limit B))))
 (BS:derives G (Le S (capacity (Succ (scope_limit B)))))
: derives G (package B R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS;normalize_limits PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;normalize_limits PBS.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (replacement_limit B) (Succ (replacement_limit B))) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_2 _ (shift_term B) (shift_term R) (shift_term T) (shift_term S) (Var 0));[relax PMR|relax PMT|relax PMS|relax PBS|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_0 G B R T
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
: derives G (package B R T).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (scope_limit B) (Succ (scope_limit B))) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_1 _ (shift_term B) (shift_term R) (shift_term T)  (Var 0));[relax PMR|relax PMT|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition construct G B R T
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
: derives G (package B R T).
Proof. exact (after_0 G B R T MR MT). Defined.
Definition universal : derives [] (All (All (All
 (Imp (ArithmeticCheckerFacts.model (Var 2) (Var 1) (Succ (Var 2)))
 (Imp (ArithmeticNormalizedFacts.model (Var 2) (Var 1) (Succ (Var 2)) (Var 0) (Succ (Var 2)))
 (package (Var 2) (Var 1) (Var 0))))))).
Proof. repeat apply all_intro;repeat apply imp_intro;apply construct;[apply under,here|apply here]. Defined.
End ArithmeticTypingShiftModelConstruction.
Print Assumptions ArithmeticTypingShiftModelConstruction.construct.
Print Assumptions ArithmeticTypingShiftModelConstruction.universal.
