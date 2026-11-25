(** Construct actual EnvShift and output EnvScope in the same worker.
    Capacities depend only polynomially on the input query. Both temporary
    models are constructed and eliminated; no source-carrier inclusion or
    normality model is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticOriginalModelExistence
 ArithmeticPolynomialEnvironmentBounds ArithmeticPolynomialEnvironmentSyntax ArithmeticPolynomialEnvironmentTotality
 ArithmeticPolynomialEnvironmentScopeRecovery.
Module ArithmeticFixedPolynomialEnvironmentShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticPolynomialEnvironmentSyntax.ArithmeticPolynomialEnvironmentSyntax.
Definition seed n k E:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;k;E].
Definition source_limit n k E:=ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit (seed n k E).
Definition original_capacity n k E:=ArithmeticPolynomialEnvironmentBounds.original (seed n k E).
Definition worker_capacity n k E:=ArithmeticPolynomialEnvironmentBounds.worker (seed n k E).
Lemma seed_rename n k E rho : rename_term rho (seed n k E)=seed (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold seed,ArithmeticHereditaryProgram.query;rewrite invoke_rename;reflexivity. Qed.
Lemma seed_subst n k E sigma : subst_term sigma (seed n k E)=seed (subst_term sigma n) (subst_term sigma k) (subst_term sigma E).
Proof. unfold seed,ArithmeticHereditaryProgram.query;rewrite invoke_subst;reflexivity. Qed.
Lemma source_limit_rename n k E rho : rename_term rho (source_limit n k E)=source_limit (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold source_limit;rewrite ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit_rename,seed_rename;reflexivity. Qed.
Lemma source_limit_subst n k E sigma : subst_term sigma (source_limit n k E)=source_limit (subst_term sigma n) (subst_term sigma k) (subst_term sigma E).
Proof. unfold source_limit;rewrite ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit_subst,seed_subst;reflexivity. Qed.
Lemma original_capacity_rename n k E rho : rename_term rho (original_capacity n k E)=original_capacity (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold original_capacity;rewrite ArithmeticPolynomialEnvironmentBounds.original_rename,seed_rename;reflexivity. Qed.
Lemma original_capacity_subst n k E sigma : subst_term sigma (original_capacity n k E)=original_capacity (subst_term sigma n) (subst_term sigma k) (subst_term sigma E).
Proof. unfold original_capacity;rewrite ArithmeticPolynomialEnvironmentBounds.original_subst,seed_subst;reflexivity. Qed.
Lemma worker_capacity_rename n k E rho : rename_term rho (worker_capacity n k E)=worker_capacity (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold worker_capacity;rewrite ArithmeticPolynomialEnvironmentBounds.worker_rename,seed_rename;reflexivity. Qed.
Lemma worker_capacity_subst n k E sigma : subst_term sigma (worker_capacity n k E)=worker_capacity (subst_term sigma n) (subst_term sigma k) (subst_term sigma E).
Proof. unfold worker_capacity;rewrite ArithmeticPolynomialEnvironmentBounds.worker_subst,seed_subst;reflexivity. Qed.
Definition from_models G B R W T n k E X Y
 (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (CS:derives G (Le (original_capacity n k E) B))
 (CW:derives G (Le (worker_capacity n k E) W))
 (MX:derives G (model (source_limit n k E) X (Succ (source_limit n k E))))
 (MY:derives G (ArithmeticHereditaryFacts.model (seed n k E) X (Succ (source_limit n k E)) Y (Succ (seed n k E))))
 (HS:derives G (fact T (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E])) :
 derives G (certificate W T n k E).
Proof.
 pose proof (ArithmeticPolynomialEnvironmentScopeRecovery.recover G B R W T
 (source_limit n k E) X (seed n k E) Y E n k MR MW MX MY
 (reflexive G (source_limit n k E)) HS (reflexive G (seed n k E))) as H.
 exact (ArithmeticPolynomialEnvironmentTotality.shift_total G (source_limit n k E) (seed n k E) X
 B R Y W T n k E MX MR MY MW CS CW H).
Defined.
Definition with_original G B R W T n k E X
 (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (CS:derives G (Le (original_capacity n k E) B))
 (CW:derives G (Le (worker_capacity n k E) W))
 (MX:derives G (model (source_limit n k E) X (Succ (source_limit n k E))))
 (HS:derives G (fact T (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E])) :
 derives G (certificate W T n k E).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MW) as PW;rewrite ArithmeticHereditaryFacts.model_rename in PW.
 pose proof (renaming _ _ Datatypes.S CS) as PS;cbn [rename_formula] in PS;rewrite original_capacity_rename in PS.
 pose proof (renaming _ _ Datatypes.S CW) as PC;cbn [rename_formula] in PC;rewrite worker_capacity_rename in PC.
 pose proof (renaming _ _ Datatypes.S MX) as PX;rewrite model_rename,source_limit_rename in PX;cbn [rename_term] in PX;rewrite source_limit_rename in PX.
 pose proof (renaming _ _ Datatypes.S HS) as PH;rewrite fact_rename in PH;cbn [map] in PH.
 pose proof (ArithmeticHereditaryFacts.exists_model G (seed n k E) X (Succ (source_limit n k E)) (Succ (seed n k E))) as HX.
 unfold BEx,shift_term in HX;cbn [rename_term] in HX;rewrite ?source_limit_rename,?seed_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite certificate_rename.
 eapply (from_models _ (shift_term B) (shift_term R) (shift_term W) (shift_term T)
 (shift_term n) (shift_term k) (shift_term E) (shift_term X) (Var 0));
 [apply under;exact PR|apply under;exact PW|apply under;exact PS|apply under;exact PC|
 apply under;exact PX|eapply and_right;apply here|apply under;exact PH].
Defined.
Definition construct G B R W T n k E
 (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (CS:derives G (Le (original_capacity n k E) B))
 (CW:derives G (Le (worker_capacity n k E) W))
 (HS:derives G (fact T (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E])) :
 derives G (certificate W T n k E).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MW) as PW;rewrite ArithmeticHereditaryFacts.model_rename in PW.
 pose proof (renaming _ _ Datatypes.S CS) as PS;cbn [rename_formula] in PS;rewrite original_capacity_rename in PS.
 pose proof (renaming _ _ Datatypes.S CW) as PC;cbn [rename_formula] in PC;rewrite worker_capacity_rename in PC.
 pose proof (renaming _ _ Datatypes.S HS) as PH;rewrite fact_rename in PH;cbn [map] in PH.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (source_limit n k E) (Succ (source_limit n k E))) as HX.
 unfold BEx,shift_term in HX;cbn [rename_term] in HX;rewrite ?source_limit_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite certificate_rename.
 eapply (with_original _ (shift_term B) (shift_term R) (shift_term W) (shift_term T)
 (shift_term n) (shift_term k) (shift_term E) (Var 0));
 [apply under;exact PR|apply under;exact PW|apply under;exact PS|apply under;exact PC|
 eapply and_right;apply here|apply under;exact PH].
Defined.
End ArithmeticFixedPolynomialEnvironmentShift.
Print Assumptions ArithmeticFixedPolynomialEnvironmentShift.construct.
