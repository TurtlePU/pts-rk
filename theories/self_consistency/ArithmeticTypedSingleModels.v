(** Construct all seven earlier tables and reuse the existing typed-lift
    model package. Every table is an actual bounded least-model witness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticNormalizedModelExistence
 ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram
 ArithmeticHereditaryNormalSetup ArithmeticIteratedEnvironmentBounds ArithmeticTypedLiftModelLimits
 ArithmeticTypedLiftSetup ArithmeticTypedLiftModelConstruction ArithmeticTypedSingleModelLimits ArithmeticTypedSingleModelSyntax
 ArithmeticTypedSinglePackage ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticCheckerProgram.
Module ArithmeticTypedSingleModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTypedSingleModelLimits.ArithmeticTypedSingleModelLimits
 ArithmeticTypedSingleModelSyntax.ArithmeticTypedSingleModelSyntax.
Lemma capacity_rename f t : rename_term f (capacity t)=capacity (rename_term f t). Proof. reflexivity. Qed.
Lemma successor_rename f t : rename_term f (Succ t)=Succ (rename_term f t). Proof. reflexivity. Qed.
Ltac normalize_limits H := rewrite ?capacity_rename,?successor_rename,?lookup_limit_rename,
 ?syntax_limit_rename,?normal_limit_rename,?worker_limit_rename,?entry_limit_rename in H.
Definition after_7 G P R N IR IN IT IU IA
 (MR:derives G (ArithmeticCheckerFacts.model (lookup_limit P) R (Succ (lookup_limit P))))
 (BR:derives G (Le R (capacity (Succ (lookup_limit P)))))
 (MN:derives G (ArithmeticNormalizedFacts.model (ArithmeticHereditaryNormalSetup.normal_bound P) R (Succ (lookup_limit P)) N (Succ (ArithmeticHereditaryNormalSetup.normal_bound P))))
 (BN:derives G (Le N (capacity (Succ (ArithmeticHereditaryNormalSetup.normal_bound P)))))
 (MIR:derives G (ArithmeticCheckerFacts.model (syntax_limit P) IR (Succ (syntax_limit P))))
 (BIR:derives G (Le IR (capacity (Succ (syntax_limit P)))))
 (MIN:derives G (ArithmeticNormalizedFacts.model (normal_limit P) IR (Succ (syntax_limit P)) IN (Succ (normal_limit P))))
 (BIN:derives G (Le IN (capacity (Succ (normal_limit P)))))
 (MIT:derives G (ArithmeticHereditaryFacts.model (syntax_limit P) IR (Succ (syntax_limit P)) IT (Succ (syntax_limit P))))
 (BIT:derives G (Le IT (capacity (Succ (syntax_limit P)))))
 (MIU:derives G (ArithmeticHereditaryFacts.model (worker_limit P) IR (Succ (syntax_limit P)) IU (Succ (worker_limit P))))
 (BIU:derives G (Le IU (capacity (Succ (worker_limit P)))))
 (MIA:derives G (ArithmeticVariableEnvironmentProgram.model (entry_limit P) IR (Succ (syntax_limit P)) IA (Succ (entry_limit P))))
 (BIA:derives G (Le IA (capacity (Succ (entry_limit P)))))
 : derives G (auxiliary P).
Proof.
 eapply introduce.
 - unfold storage;eapply transitive;[exact BR|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold auxiliary_limit;ArithmeticTypedLiftModelLimits.sum_cover.
 - unfold storage;eapply transitive;[exact BN|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold auxiliary_limit;ArithmeticTypedLiftModelLimits.sum_cover.
 - unfold storage;eapply transitive;[exact BIR|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold auxiliary_limit;ArithmeticTypedLiftModelLimits.sum_cover.
 - unfold storage;eapply transitive;[exact BIN|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold auxiliary_limit;ArithmeticTypedLiftModelLimits.sum_cover.
 - unfold storage;eapply transitive;[exact BIT|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold auxiliary_limit;ArithmeticTypedLiftModelLimits.sum_cover.
 - unfold storage;eapply transitive;[exact BIU|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold auxiliary_limit;ArithmeticTypedLiftModelLimits.sum_cover.
 - unfold storage;eapply transitive;[exact BIA|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold auxiliary_limit;ArithmeticTypedLiftModelLimits.sum_cover.
 - do 7 (apply and_intro;[assumption|]);apply eq_reflexivity.
Defined.
Definition after_6 G P R N IR IN IT IU
 (MR:derives G (ArithmeticCheckerFacts.model (lookup_limit P) R (Succ (lookup_limit P))))
 (BR:derives G (Le R (capacity (Succ (lookup_limit P)))))
 (MN:derives G (ArithmeticNormalizedFacts.model (ArithmeticHereditaryNormalSetup.normal_bound P) R (Succ (lookup_limit P)) N (Succ (ArithmeticHereditaryNormalSetup.normal_bound P))))
 (BN:derives G (Le N (capacity (Succ (ArithmeticHereditaryNormalSetup.normal_bound P)))))
 (MIR:derives G (ArithmeticCheckerFacts.model (syntax_limit P) IR (Succ (syntax_limit P))))
 (BIR:derives G (Le IR (capacity (Succ (syntax_limit P)))))
 (MIN:derives G (ArithmeticNormalizedFacts.model (normal_limit P) IR (Succ (syntax_limit P)) IN (Succ (normal_limit P))))
 (BIN:derives G (Le IN (capacity (Succ (normal_limit P)))))
 (MIT:derives G (ArithmeticHereditaryFacts.model (syntax_limit P) IR (Succ (syntax_limit P)) IT (Succ (syntax_limit P))))
 (BIT:derives G (Le IT (capacity (Succ (syntax_limit P)))))
 (MIU:derives G (ArithmeticHereditaryFacts.model (worker_limit P) IR (Succ (syntax_limit P)) IU (Succ (worker_limit P))))
 (BIU:derives G (Le IU (capacity (Succ (worker_limit P)))))
 : derives G (auxiliary P).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;normalize_limits PMN;cbn [rename_term] in PMN.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;normalize_limits PBN;cbn [rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S MIR) as PMIR;rewrite ArithmeticCheckerFacts.model_rename in PMIR;normalize_limits PMIR;cbn [rename_term] in PMIR.
 pose proof (renaming _ _ Datatypes.S BIR) as PBIR;cbn [rename_formula] in PBIR;normalize_limits PBIR;cbn [rename_term] in PBIR.
 pose proof (renaming _ _ Datatypes.S MIN) as PMIN;rewrite ArithmeticNormalizedFacts.model_rename in PMIN;normalize_limits PMIN;cbn [rename_term] in PMIN.
 pose proof (renaming _ _ Datatypes.S BIN) as PBIN;cbn [rename_formula] in PBIN;normalize_limits PBIN;cbn [rename_term] in PBIN.
 pose proof (renaming _ _ Datatypes.S MIT) as PMIT;rewrite ArithmeticHereditaryFacts.model_rename in PMIT;normalize_limits PMIT;cbn [rename_term] in PMIT.
 pose proof (renaming _ _ Datatypes.S BIT) as PBIT;cbn [rename_formula] in PBIT;normalize_limits PBIT;cbn [rename_term] in PBIT.
 pose proof (renaming _ _ Datatypes.S MIU) as PMIU;rewrite ArithmeticHereditaryFacts.model_rename in PMIU;normalize_limits PMIU;cbn [rename_term] in PMIU.
 pose proof (renaming _ _ Datatypes.S BIU) as PBIU;cbn [rename_formula] in PBIU;normalize_limits PBIU;cbn [rename_term] in PBIU.
 pose proof (ArithmeticVariableEnvironmentProgram.exists_model G (entry_limit P) IR (Succ (syntax_limit P)) (Succ (entry_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite auxiliary_rename.
 eapply (after_7 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S P) (shift_term R) (shift_term N) (shift_term IR) (shift_term IN) (shift_term IT) (shift_term IU) (Var 0));[relax PMR|relax PBR|relax PMN|relax PBN|relax PMIR|relax PBIR|relax PMIN|relax PBIN|relax PMIT|relax PBIT|relax PMIU|relax PBIU|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_5 G P R N IR IN IT
 (MR:derives G (ArithmeticCheckerFacts.model (lookup_limit P) R (Succ (lookup_limit P))))
 (BR:derives G (Le R (capacity (Succ (lookup_limit P)))))
 (MN:derives G (ArithmeticNormalizedFacts.model (ArithmeticHereditaryNormalSetup.normal_bound P) R (Succ (lookup_limit P)) N (Succ (ArithmeticHereditaryNormalSetup.normal_bound P))))
 (BN:derives G (Le N (capacity (Succ (ArithmeticHereditaryNormalSetup.normal_bound P)))))
 (MIR:derives G (ArithmeticCheckerFacts.model (syntax_limit P) IR (Succ (syntax_limit P))))
 (BIR:derives G (Le IR (capacity (Succ (syntax_limit P)))))
 (MIN:derives G (ArithmeticNormalizedFacts.model (normal_limit P) IR (Succ (syntax_limit P)) IN (Succ (normal_limit P))))
 (BIN:derives G (Le IN (capacity (Succ (normal_limit P)))))
 (MIT:derives G (ArithmeticHereditaryFacts.model (syntax_limit P) IR (Succ (syntax_limit P)) IT (Succ (syntax_limit P))))
 (BIT:derives G (Le IT (capacity (Succ (syntax_limit P)))))
 : derives G (auxiliary P).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;normalize_limits PMN;cbn [rename_term] in PMN.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;normalize_limits PBN;cbn [rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S MIR) as PMIR;rewrite ArithmeticCheckerFacts.model_rename in PMIR;normalize_limits PMIR;cbn [rename_term] in PMIR.
 pose proof (renaming _ _ Datatypes.S BIR) as PBIR;cbn [rename_formula] in PBIR;normalize_limits PBIR;cbn [rename_term] in PBIR.
 pose proof (renaming _ _ Datatypes.S MIN) as PMIN;rewrite ArithmeticNormalizedFacts.model_rename in PMIN;normalize_limits PMIN;cbn [rename_term] in PMIN.
 pose proof (renaming _ _ Datatypes.S BIN) as PBIN;cbn [rename_formula] in PBIN;normalize_limits PBIN;cbn [rename_term] in PBIN.
 pose proof (renaming _ _ Datatypes.S MIT) as PMIT;rewrite ArithmeticHereditaryFacts.model_rename in PMIT;normalize_limits PMIT;cbn [rename_term] in PMIT.
 pose proof (renaming _ _ Datatypes.S BIT) as PBIT;cbn [rename_formula] in PBIT;normalize_limits PBIT;cbn [rename_term] in PBIT.
 pose proof (ArithmeticHereditaryFacts.exists_model G (worker_limit P) IR (Succ (syntax_limit P)) (Succ (worker_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite auxiliary_rename.
 eapply (after_6 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S P) (shift_term R) (shift_term N) (shift_term IR) (shift_term IN) (shift_term IT) (Var 0));[relax PMR|relax PBR|relax PMN|relax PBN|relax PMIR|relax PBIR|relax PMIN|relax PBIN|relax PMIT|relax PBIT|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_4 G P R N IR IN
 (MR:derives G (ArithmeticCheckerFacts.model (lookup_limit P) R (Succ (lookup_limit P))))
 (BR:derives G (Le R (capacity (Succ (lookup_limit P)))))
 (MN:derives G (ArithmeticNormalizedFacts.model (ArithmeticHereditaryNormalSetup.normal_bound P) R (Succ (lookup_limit P)) N (Succ (ArithmeticHereditaryNormalSetup.normal_bound P))))
 (BN:derives G (Le N (capacity (Succ (ArithmeticHereditaryNormalSetup.normal_bound P)))))
 (MIR:derives G (ArithmeticCheckerFacts.model (syntax_limit P) IR (Succ (syntax_limit P))))
 (BIR:derives G (Le IR (capacity (Succ (syntax_limit P)))))
 (MIN:derives G (ArithmeticNormalizedFacts.model (normal_limit P) IR (Succ (syntax_limit P)) IN (Succ (normal_limit P))))
 (BIN:derives G (Le IN (capacity (Succ (normal_limit P)))))
 : derives G (auxiliary P).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;normalize_limits PMN;cbn [rename_term] in PMN.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;normalize_limits PBN;cbn [rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S MIR) as PMIR;rewrite ArithmeticCheckerFacts.model_rename in PMIR;normalize_limits PMIR;cbn [rename_term] in PMIR.
 pose proof (renaming _ _ Datatypes.S BIR) as PBIR;cbn [rename_formula] in PBIR;normalize_limits PBIR;cbn [rename_term] in PBIR.
 pose proof (renaming _ _ Datatypes.S MIN) as PMIN;rewrite ArithmeticNormalizedFacts.model_rename in PMIN;normalize_limits PMIN;cbn [rename_term] in PMIN.
 pose proof (renaming _ _ Datatypes.S BIN) as PBIN;cbn [rename_formula] in PBIN;normalize_limits PBIN;cbn [rename_term] in PBIN.
 pose proof (ArithmeticHereditaryFacts.exists_model G (syntax_limit P) IR (Succ (syntax_limit P)) (Succ (syntax_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite auxiliary_rename.
 eapply (after_5 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S P) (shift_term R) (shift_term N) (shift_term IR) (shift_term IN) (Var 0));[relax PMR|relax PBR|relax PMN|relax PBN|relax PMIR|relax PBIR|relax PMIN|relax PBIN|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_3 G P R N IR
 (MR:derives G (ArithmeticCheckerFacts.model (lookup_limit P) R (Succ (lookup_limit P))))
 (BR:derives G (Le R (capacity (Succ (lookup_limit P)))))
 (MN:derives G (ArithmeticNormalizedFacts.model (ArithmeticHereditaryNormalSetup.normal_bound P) R (Succ (lookup_limit P)) N (Succ (ArithmeticHereditaryNormalSetup.normal_bound P))))
 (BN:derives G (Le N (capacity (Succ (ArithmeticHereditaryNormalSetup.normal_bound P)))))
 (MIR:derives G (ArithmeticCheckerFacts.model (syntax_limit P) IR (Succ (syntax_limit P))))
 (BIR:derives G (Le IR (capacity (Succ (syntax_limit P)))))
 : derives G (auxiliary P).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;normalize_limits PMN;cbn [rename_term] in PMN.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;normalize_limits PBN;cbn [rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S MIR) as PMIR;rewrite ArithmeticCheckerFacts.model_rename in PMIR;normalize_limits PMIR;cbn [rename_term] in PMIR.
 pose proof (renaming _ _ Datatypes.S BIR) as PBIR;cbn [rename_formula] in PBIR;normalize_limits PBIR;cbn [rename_term] in PBIR.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (normal_limit P) IR (Succ (syntax_limit P)) (Succ (normal_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite auxiliary_rename.
 eapply (after_4 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S P) (shift_term R) (shift_term N) (shift_term IR) (Var 0));[relax PMR|relax PBR|relax PMN|relax PBN|relax PMIR|relax PBIR|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_2 G P R N
 (MR:derives G (ArithmeticCheckerFacts.model (lookup_limit P) R (Succ (lookup_limit P))))
 (BR:derives G (Le R (capacity (Succ (lookup_limit P)))))
 (MN:derives G (ArithmeticNormalizedFacts.model (ArithmeticHereditaryNormalSetup.normal_bound P) R (Succ (lookup_limit P)) N (Succ (ArithmeticHereditaryNormalSetup.normal_bound P))))
 (BN:derives G (Le N (capacity (Succ (ArithmeticHereditaryNormalSetup.normal_bound P)))))
 : derives G (auxiliary P).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;normalize_limits PMN;cbn [rename_term] in PMN.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;normalize_limits PBN;cbn [rename_term] in PBN.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (syntax_limit P) (Succ (syntax_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite auxiliary_rename.
 eapply (after_3 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S P) (shift_term R) (shift_term N) (Var 0));[relax PMR|relax PBR|relax PMN|relax PBN|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_1 G P R
 (MR:derives G (ArithmeticCheckerFacts.model (lookup_limit P) R (Succ (lookup_limit P))))
 (BR:derives G (Le R (capacity (Succ (lookup_limit P)))))
 : derives G (auxiliary P).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (ArithmeticHereditaryNormalSetup.normal_bound P) R (Succ (lookup_limit P)) (Succ (ArithmeticHereditaryNormalSetup.normal_bound P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite auxiliary_rename.
 eapply (after_2 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S P) (shift_term R) (Var 0));[relax PMR|relax PBR|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_0 G P
 : derives G (auxiliary P).
Proof.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (lookup_limit P) (Succ (lookup_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite auxiliary_rename.
 eapply (after_1 _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S P)  (Var 0));[eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition construct G P (MP:derives G (ArithmeticHereditaryNormalSetup.conditions P)) : derives G (package P).
Proof. apply and_intro;[apply after_0|apply ArithmeticTypedLiftModelConstruction.construct;exact MP]. Defined.
Definition construct_environment G P R N IR IN IT IU IA a r n D A u b bv
 (HM:derives G (point P R N IR IN IT IU IA))
 (ML:derives G (ArithmeticTypedLiftSetup.conditions (ArithmeticTypedLiftModelLimits.instance P (template P) a)))
 (TA:derives G (ArithmeticTypedEnvironmentSyntax.typing P n D A (unary TSort b)))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal P n A))
 (TU:derives G (ArithmeticTypedEnvironmentSyntax.typing P n D u A))
 (NU:derives G (ArithmeticHereditaryNormalSyntax.normal P n u))
 (HN:derives G (ArithmeticCheckerFacts.fact (ArithmeticHereditaryNormalSetup.syntax_table P)
 (Succ (ArithmeticHereditaryNormalSetup.syntax_bound P)) ArithmeticCheckerProgram.Natural [b;bv]))
 (BR:derives G (Le bv r)) (BW:derives G (Le r (syntax_limit P))) : derives G
 (ArithmeticTypedSinglePackage.result (instance P R N IR IN IT IU IA a) r n D A u).
Proof. eapply ArithmeticTypedSinglePackage.construct;
 [exact (ready G P R N IR IN IT IU IA a HM ML)|exact TA|exact NA|exact TU|exact NU|exact HN|exact BR|exact BW]. Defined.

End ArithmeticTypedSingleModels.
Print Assumptions ArithmeticTypedSingleModels.after_0.
Print Assumptions ArithmeticTypedSingleModels.construct.
Print Assumptions ArithmeticTypedSingleModels.construct_environment.
