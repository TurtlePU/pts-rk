(** Six actual finite least tables, constructed by EA bounded Separation.
    The normal readback target stays fixed during structural recursion; its
    final erasure table is constructed once. No normalization premise occurs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticFiniteSetActions
 ArithmeticOriginalModelExistence ArithmeticNormalizedModelExistence ArithmeticCheckerFacts ArithmeticNormalizedFacts
 ArithmeticHeadPathProgram ArithmeticReadbackTraceProgram ArithmeticReadbackCostProgram
 ArithmeticStandardTraceParameters ArithmeticStandardTraceLimits ArithmeticStandardTraceModelSyntax.
Module ArithmeticStandardTraceModelConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters ArithmeticStandardTraceLimits.ArithmeticStandardTraceLimits
 ArithmeticStandardTraceModelSyntax.ArithmeticStandardTraceModelSyntax.
Lemma capacity_rename f t : rename_term f (capacity t)=capacity (rename_term f t). Proof. reflexivity. Qed.
Lemma successor_rename f t : rename_term f (Succ t)=Succ (rename_term f t). Proof. reflexivity. Qed.
Ltac normalize_limits X := rewrite ?capacity_rename,?successor_rename,?syntax_limit_rename,?normal_limit_rename,?trace_limit_rename,?cost_limit_rename,?erasure_limit_rename in X.
Definition after_6 G P R T H J K U
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit P) R (Succ (syntax_limit P))))
 (BR:derives G (Le R (capacity (Succ (syntax_limit P)))))
 (MT:derives G (ArithmeticNormalizedFacts.model (normal_limit P) R (Succ (syntax_limit P)) T (Succ (normal_limit P))))
 (BT:derives G (Le T (capacity (Succ (normal_limit P)))))
 (MH:derives G (ArithmeticHeadPathProgram.model (path_bound P) T (Succ (normal_limit P)) H))
 (BH:derives G (Le H (capacity (Succ (path_bound P)))))
 (MJ:derives G (ArithmeticReadbackTraceProgram.model (trace_limit P) T (Succ (normal_limit P)) J))
 (BJ:derives G (Le J (capacity (Succ (trace_limit P)))))
 (MK:derives G (ArithmeticReadbackCostProgram.model (cost_limit P) T (Succ (normal_limit P)) K))
 (BK:derives G (Le K (capacity (Succ (cost_limit P)))))
 (MU:derives G (ArithmeticNormalizedFacts.model (erasure_limit P) R (Succ (syntax_limit P)) U (Succ (erasure_limit P))))
 (BU:derives G (Le U (capacity (Succ (erasure_limit P)))))
 : derives G (package P).
Proof.
 eapply (introduce G P R T H J K U).
 - unfold storage;eapply transitive;[exact BR|apply capacity_monotone].
   unfold model_limit;sum_cover.
 - unfold storage;eapply transitive;[exact BT|apply capacity_monotone].
   unfold model_limit;sum_cover.
 - unfold storage;eapply transitive;[exact BH|apply capacity_monotone].
   unfold model_limit;sum_cover.
 - unfold storage;eapply transitive;[exact BJ|apply capacity_monotone].
   unfold model_limit;sum_cover.
 - unfold storage;eapply transitive;[exact BK|apply capacity_monotone].
   unfold model_limit;sum_cover.
 - unfold storage;eapply transitive;[exact BU|apply capacity_monotone].
   unfold model_limit;sum_cover.
 - unfold point;apply and_intro;[exact MR|];apply and_intro;[exact MT|];apply and_intro;[exact MH|];apply and_intro;[exact MJ|];apply and_intro;[exact MK|];apply and_intro;[exact MU|];apply eq_reflexivity.
Defined.
Definition after_5 G P R T H J K
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit P) R (Succ (syntax_limit P))))
 (BR:derives G (Le R (capacity (Succ (syntax_limit P)))))
 (MT:derives G (ArithmeticNormalizedFacts.model (normal_limit P) R (Succ (syntax_limit P)) T (Succ (normal_limit P))))
 (BT:derives G (Le T (capacity (Succ (normal_limit P)))))
 (MH:derives G (ArithmeticHeadPathProgram.model (path_bound P) T (Succ (normal_limit P)) H))
 (BH:derives G (Le H (capacity (Succ (path_bound P)))))
 (MJ:derives G (ArithmeticReadbackTraceProgram.model (trace_limit P) T (Succ (normal_limit P)) J))
 (BJ:derives G (Le J (capacity (Succ (trace_limit P)))))
 (MK:derives G (ArithmeticReadbackCostProgram.model (cost_limit P) T (Succ (normal_limit P)) K))
 (BK:derives G (Le K (capacity (Succ (cost_limit P)))))
 : derives G (package P).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;normalize_limits PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;normalize_limits PBT;cbn [rename_term] in PBT.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticHeadPathProgram.model_rename in PMH;normalize_limits PMH;cbn [rename_term] in PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;normalize_limits PBH;cbn [rename_term] in PBH.
 pose proof (renaming _ _ Datatypes.S MJ) as PMJ;rewrite ArithmeticReadbackTraceProgram.model_rename in PMJ;normalize_limits PMJ;cbn [rename_term] in PMJ.
 pose proof (renaming _ _ Datatypes.S BJ) as PBJ;cbn [rename_formula] in PBJ;normalize_limits PBJ;cbn [rename_term] in PBJ.
 pose proof (renaming _ _ Datatypes.S MK) as PMK;rewrite ArithmeticReadbackCostProgram.model_rename in PMK;normalize_limits PMK;cbn [rename_term] in PMK.
 pose proof (renaming _ _ Datatypes.S BK) as PBK;cbn [rename_formula] in PBK;normalize_limits PBK;cbn [rename_term] in PBK.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (erasure_limit P) R (Succ (syntax_limit P)) (Succ (erasure_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_6 _ (rename_parameters Datatypes.S P) (shift_term R) (shift_term T) (shift_term H) (shift_term J) (shift_term K) (Var 0));[relax PMR|relax PBR|relax PMT|relax PBT|relax PMH|relax PBH|relax PMJ|relax PBJ|relax PMK|relax PBK|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_4 G P R T H J
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit P) R (Succ (syntax_limit P))))
 (BR:derives G (Le R (capacity (Succ (syntax_limit P)))))
 (MT:derives G (ArithmeticNormalizedFacts.model (normal_limit P) R (Succ (syntax_limit P)) T (Succ (normal_limit P))))
 (BT:derives G (Le T (capacity (Succ (normal_limit P)))))
 (MH:derives G (ArithmeticHeadPathProgram.model (path_bound P) T (Succ (normal_limit P)) H))
 (BH:derives G (Le H (capacity (Succ (path_bound P)))))
 (MJ:derives G (ArithmeticReadbackTraceProgram.model (trace_limit P) T (Succ (normal_limit P)) J))
 (BJ:derives G (Le J (capacity (Succ (trace_limit P)))))
 : derives G (package P).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;normalize_limits PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;normalize_limits PBT;cbn [rename_term] in PBT.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticHeadPathProgram.model_rename in PMH;normalize_limits PMH;cbn [rename_term] in PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;normalize_limits PBH;cbn [rename_term] in PBH.
 pose proof (renaming _ _ Datatypes.S MJ) as PMJ;rewrite ArithmeticReadbackTraceProgram.model_rename in PMJ;normalize_limits PMJ;cbn [rename_term] in PMJ.
 pose proof (renaming _ _ Datatypes.S BJ) as PBJ;cbn [rename_formula] in PBJ;normalize_limits PBJ;cbn [rename_term] in PBJ.
 pose proof (ArithmeticReadbackCostProgram.exists_model G (cost_limit P) T (Succ (normal_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_5 _ (rename_parameters Datatypes.S P) (shift_term R) (shift_term T) (shift_term H) (shift_term J) (Var 0));[relax PMR|relax PBR|relax PMT|relax PBT|relax PMH|relax PBH|relax PMJ|relax PBJ|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_3 G P R T H
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit P) R (Succ (syntax_limit P))))
 (BR:derives G (Le R (capacity (Succ (syntax_limit P)))))
 (MT:derives G (ArithmeticNormalizedFacts.model (normal_limit P) R (Succ (syntax_limit P)) T (Succ (normal_limit P))))
 (BT:derives G (Le T (capacity (Succ (normal_limit P)))))
 (MH:derives G (ArithmeticHeadPathProgram.model (path_bound P) T (Succ (normal_limit P)) H))
 (BH:derives G (Le H (capacity (Succ (path_bound P)))))
 : derives G (package P).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;normalize_limits PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;normalize_limits PBT;cbn [rename_term] in PBT.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticHeadPathProgram.model_rename in PMH;normalize_limits PMH;cbn [rename_term] in PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;normalize_limits PBH;cbn [rename_term] in PBH.
 pose proof (ArithmeticReadbackTraceProgram.exists_model G (trace_limit P) T (Succ (normal_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_4 _ (rename_parameters Datatypes.S P) (shift_term R) (shift_term T) (shift_term H) (Var 0));[relax PMR|relax PBR|relax PMT|relax PBT|relax PMH|relax PBH|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_2 G P R T
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit P) R (Succ (syntax_limit P))))
 (BR:derives G (Le R (capacity (Succ (syntax_limit P)))))
 (MT:derives G (ArithmeticNormalizedFacts.model (normal_limit P) R (Succ (syntax_limit P)) T (Succ (normal_limit P))))
 (BT:derives G (Le T (capacity (Succ (normal_limit P)))))
 : derives G (package P).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;normalize_limits PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;normalize_limits PBT;cbn [rename_term] in PBT.
 pose proof (ArithmeticHeadPathProgram.exists_model G (path_bound P) T (Succ (normal_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_3 _ (rename_parameters Datatypes.S P) (shift_term R) (shift_term T) (Var 0));[relax PMR|relax PBR|relax PMT|relax PBT|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_1 G P R
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit P) R (Succ (syntax_limit P))))
 (BR:derives G (Le R (capacity (Succ (syntax_limit P)))))
 : derives G (package P).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (normal_limit P) R (Succ (syntax_limit P)) (Succ (normal_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_2 _ (rename_parameters Datatypes.S P) (shift_term R) (Var 0));[relax PMR|relax PBR|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_0 G P
 : derives G (package P).
Proof.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (syntax_limit P) (Succ (syntax_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_1 _ (rename_parameters Datatypes.S P) (Var 0));[eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition construct G P : derives G (package P).
Proof. apply after_0. Defined.
End ArithmeticStandardTraceModelConstruction.
Print Assumptions ArithmeticStandardTraceModelConstruction.construct.
