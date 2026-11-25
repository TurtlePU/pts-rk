(** Construct all four typed-environment models from a numeric bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticNormalizedModelExistence ArithmeticTypedModelSyntax ArithmeticIteratedEnvironmentBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryFacts ArithmeticEnvironmentInvariantProgram.
Module ArithmeticTypedModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.
Lemma capacity_rename f t : rename_term f (capacity t)=capacity (rename_term f t). Proof. reflexivity. Qed.
Lemma successor_rename f t : rename_term f (Succ t)=Succ (rename_term f t). Proof. reflexivity. Qed.
Ltac normalize_limits H := rewrite ?capacity_rename,?successor_rename,?syntax_limit_rename,?normal_limit_rename,?entry_limit_rename in H.
Definition after_4 G W R N T A
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit W) R (Succ (syntax_limit W))))
 (BR:derives G (Le R (capacity (Succ (syntax_limit W)))))
 (MN:derives G (ArithmeticNormalizedFacts.model (normal_limit W) R (Succ (syntax_limit W)) N (Succ (normal_limit W))))
 (BN:derives G (Le N (capacity (Succ (normal_limit W)))))
 (MT:derives G (ArithmeticHereditaryFacts.model (W) R (Succ (syntax_limit W)) T (Succ (W))))
 (BT:derives G (Le T (capacity (Succ (W)))))
 (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup (entry_limit W) N (Succ (normal_limit W)) A (Succ (entry_limit W))))
 (BA:derives G (Le A (capacity (Succ (entry_limit W)))))
: derives G (package W).
Proof.
 eapply introduce.
 - unfold storage;eapply transitive;[exact BR|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - unfold storage;eapply transitive;[exact BN|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - unfold storage;eapply transitive;[exact BT|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - unfold storage;eapply transitive;[exact BA|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone].
   unfold model_limit;sum_cover.
 - apply and_intro;[exact MR|apply and_intro;[exact MN|apply and_intro;assumption]].
Defined.
Definition after_3 G W R N T
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit W) R (Succ (syntax_limit W))))
 (BR:derives G (Le R (capacity (Succ (syntax_limit W)))))
 (MN:derives G (ArithmeticNormalizedFacts.model (normal_limit W) R (Succ (syntax_limit W)) N (Succ (normal_limit W))))
 (BN:derives G (Le N (capacity (Succ (normal_limit W)))))
 (MT:derives G (ArithmeticHereditaryFacts.model (W) R (Succ (syntax_limit W)) T (Succ (W))))
 (BT:derives G (Le T (capacity (Succ (W)))))
: derives G (package W).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;normalize_limits PMN;cbn [rename_term] in PMN.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;normalize_limits PBN;cbn [rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;normalize_limits PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;normalize_limits PBT;cbn [rename_term] in PBT.
 pose proof (ArithmeticEnvironmentInvariantProgram.exists_model G Lookup (entry_limit W) N (Succ (normal_limit W)) (Succ (entry_limit W))) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists;cbn [rename_term] in HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_4 _ (shift_term W) (shift_term R) (shift_term N) (shift_term T) (Var 0));[relax PMR|relax PBR|relax PMN|relax PBN|relax PMT|relax PBT|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_2 G W R N
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit W) R (Succ (syntax_limit W))))
 (BR:derives G (Le R (capacity (Succ (syntax_limit W)))))
 (MN:derives G (ArithmeticNormalizedFacts.model (normal_limit W) R (Succ (syntax_limit W)) N (Succ (normal_limit W))))
 (BN:derives G (Le N (capacity (Succ (normal_limit W)))))
: derives G (package W).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;normalize_limits PMN;cbn [rename_term] in PMN.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;normalize_limits PBN;cbn [rename_term] in PBN.
 pose proof (ArithmeticHereditaryFacts.exists_model G (W) R (Succ (syntax_limit W)) (Succ (W))) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists;cbn [rename_term] in HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_3 _ (shift_term W) (shift_term R) (shift_term N) (Var 0));[relax PMR|relax PBR|relax PMN|relax PBN|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_1 G W R
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit W) R (Succ (syntax_limit W))))
 (BR:derives G (Le R (capacity (Succ (syntax_limit W)))))
: derives G (package W).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;normalize_limits PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;normalize_limits PBR;cbn [rename_term] in PBR.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (normal_limit W) R (Succ (syntax_limit W)) (Succ (normal_limit W))) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists;cbn [rename_term] in HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_2 _ (shift_term W) (shift_term R) (Var 0));[relax PMR|relax PBR|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_0 G W
: derives G (package W).
Proof.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (syntax_limit W) (Succ (syntax_limit W))) as HExists;unfold BEx,shift_term in HExists;normalize_limits HExists;cbn [rename_term] in HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_1 _ (shift_term W)  (Var 0));[eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition construct G W : derives G (package W).
Proof. apply after_0. Defined.
Definition universal : derives [] (All (package (Var 0))).
Proof. apply all_intro,construct. Defined.
End ArithmeticTypedModels.
Print Assumptions ArithmeticTypedModels.construct.
Print Assumptions ArithmeticTypedModels.universal.
