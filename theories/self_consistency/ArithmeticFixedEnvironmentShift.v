(** Construct EnvShift in the exact source worker table. Helper models are
    recovered from the literal input query and eliminated. Capacities depend
    only on n, k and E, not on any input model carrier or hidden certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticEnvironmentScopeRecovery ArithmeticEnvironmentShiftBounds
 ArithmeticEnvironmentShiftSyntax ArithmeticEnvironmentShiftTotality ArithmeticShiftEnvelopes ArithmeticOriginalModelExistence.
Module ArithmeticFixedEnvironmentShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition seed n k E:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;k;E].
Definition source_limit n k E:=ArithmeticEnvironmentScopeRecovery.syntax_limit (seed n k E).
Definition original_capacity n k E:=ArithmeticShiftEnvelopes.limit (source_limit n k E).
Definition worker_capacity n k E:=ArithmeticEnvironmentShiftBounds.limit (source_limit n k E) (seed n k E).
Definition certificate N n k E:=ArithmeticEnvironmentShiftSyntax.certificate (source_limit n k E) (seed n k E)
 (worker_bound N) (worker_table N) n k E.
Lemma seed_rename n k E rho : rename_term rho (seed n k E)=seed (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold seed,ArithmeticHereditaryProgram.query;rewrite invoke_rename;reflexivity. Qed.
Lemma seed_subst n k E sigma : subst_term sigma (seed n k E)=seed (subst_term sigma n) (subst_term sigma k) (subst_term sigma E).
Proof. unfold seed,ArithmeticHereditaryProgram.query;rewrite invoke_subst;reflexivity. Qed.
Lemma source_limit_rename n k E rho : rename_term rho (source_limit n k E)=source_limit (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold source_limit;rewrite ArithmeticEnvironmentScopeRecovery.syntax_limit_rename,seed_rename;reflexivity. Qed.
Lemma source_limit_subst n k E sigma : subst_term sigma (source_limit n k E)=source_limit (subst_term sigma n) (subst_term sigma k) (subst_term sigma E).
Proof. unfold source_limit;rewrite ArithmeticEnvironmentScopeRecovery.syntax_limit_subst,seed_subst;reflexivity. Qed.
Lemma original_capacity_rename n k E rho : rename_term rho (original_capacity n k E)=original_capacity (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold original_capacity;rewrite ArithmeticShiftEnvelopes.limit_rename,source_limit_rename;reflexivity. Qed.
Lemma original_capacity_subst n k E sigma : subst_term sigma (original_capacity n k E)=original_capacity (subst_term sigma n) (subst_term sigma k) (subst_term sigma E).
Proof. unfold original_capacity;rewrite ArithmeticShiftEnvelopes.limit_subst,source_limit_subst;reflexivity. Qed.
Lemma worker_capacity_rename n k E rho : rename_term rho (worker_capacity n k E)=worker_capacity (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold worker_capacity;rewrite ArithmeticEnvironmentShiftBounds.limit_rename,source_limit_rename,seed_rename;reflexivity. Qed.
Lemma worker_capacity_subst n k E sigma : subst_term sigma (worker_capacity n k E)=worker_capacity (subst_term sigma n) (subst_term sigma k) (subst_term sigma E).
Proof. unfold worker_capacity;rewrite ArithmeticEnvironmentShiftBounds.limit_subst,source_limit_subst,seed_subst;reflexivity. Qed.
Lemma certificate_rename N n k E rho : rename_formula rho (certificate N n k E)=certificate
 (rename_parameters rho N) (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold certificate;rewrite ArithmeticEnvironmentShiftSyntax.certificate_rename,source_limit_rename,seed_rename;reflexivity. Qed.
Lemma certificate_subst N n k E sigma : subst_formula sigma (certificate N n k E)=certificate
 (subst_parameters sigma N) (subst_term sigma n) (subst_term sigma k) (subst_term sigma E).
Proof. unfold certificate;rewrite ArithmeticEnvironmentShiftSyntax.certificate_subst,source_limit_subst,seed_subst;reflexivity. Qed.
Lemma certificate_bounded N n k E : bounded (certificate N n k E).
Proof. apply ArithmeticEnvironmentShiftSyntax.certificate_bounded. Qed.

Definition from_models G N n k E R T
 (MN:derives G (conditions N))
 (CS:derives G (Le (original_capacity n k E) (syntax_bound N)))
 (CW:derives G (Le (worker_capacity n k E) (worker_bound N)))
 (MR:derives G (model (source_limit n k E) R (Succ (source_limit n k E))))
 (MT:derives G (ArithmeticHereditaryFacts.model (seed n k E) R (Succ (source_limit n k E)) T (Succ (seed n k E))))
 (HS:derives G (scoped N n k E)) : derives G (certificate N n k E).
Proof.
 pose proof (ArithmeticEnvironmentScopeRecovery.recover G (syntax_bound N) (syntax_table N)
  (worker_bound N) (worker_table N) (source_limit n k E) R (seed n k E) T E n k
  (original_model G N MN) (worker_model G N MN) MR MT (reflexive G (source_limit n k E))
  HS (reflexive G (seed n k E))) as H.
 exact (ArithmeticEnvironmentShiftTotality.shift_total G (source_limit n k E) (seed n k E) R
  (syntax_bound N) (syntax_table N) T (worker_bound N) (worker_table N) n k E MR
  (original_model G N MN) MT (worker_model G N MN) CS CW H).
Defined.

Definition with_original G N n k E R
 (MN:derives G (conditions N))
 (CS:derives G (Le (original_capacity n k E) (syntax_bound N)))
 (CW:derives G (Le (worker_capacity n k E) (worker_bound N)))
 (MR:derives G (model (source_limit n k E) R (Succ (source_limit n k E))))
 (HS:derives G (scoped N n k E)) : derives G (certificate N n k E).
Proof.
 pose proof (renaming _ _ S MN) as PN;rewrite conditions_rename in PN.
 pose proof (renaming _ _ S CS) as PS;cbn [rename_formula] in PS;rewrite original_capacity_rename in PS.
 pose proof (renaming _ _ S CW) as PW;cbn [rename_formula] in PW;rewrite worker_capacity_rename in PW.
 pose proof (renaming _ _ S MR) as PR;rewrite model_rename,source_limit_rename in PR;cbn [rename_term] in PR;rewrite source_limit_rename in PR.
 pose proof (renaming _ _ S HS) as PH;rewrite scoped_rename in PH.
 pose proof (ArithmeticHereditaryFacts.exists_model G (seed n k E) R (Succ (source_limit n k E)) (Succ (seed n k E))) as HX.
 unfold BEx,shift_term in HX;cbn [rename_term] in HX;rewrite ?source_limit_rename,?seed_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite certificate_rename.
 eapply (from_models _ (rename_parameters S N) (shift_term n) (shift_term k) (shift_term E) (shift_term R) (Var 0));
 [apply under;exact PN|apply under;exact PS|apply under;exact PW|apply under;exact PR|
  eapply and_right;apply here|apply under;exact PH].
Defined.

Definition construct G N n k E
 (MN:derives G (conditions N))
 (CS:derives G (Le (original_capacity n k E) (syntax_bound N)))
 (CW:derives G (Le (worker_capacity n k E) (worker_bound N)))
 (HS:derives G (scoped N n k E)) : derives G (certificate N n k E).
Proof.
 pose proof (renaming _ _ S MN) as PN;rewrite conditions_rename in PN.
 pose proof (renaming _ _ S CS) as PS;cbn [rename_formula] in PS;rewrite original_capacity_rename in PS.
 pose proof (renaming _ _ S CW) as PW;cbn [rename_formula] in PW;rewrite worker_capacity_rename in PW.
 pose proof (renaming _ _ S HS) as PH;rewrite scoped_rename in PH.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (source_limit n k E) (Succ (source_limit n k E))) as HX.
 unfold BEx,shift_term in HX;cbn [rename_term] in HX;rewrite ?source_limit_rename in HX.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite certificate_rename.
 eapply (with_original _ (rename_parameters S N) (shift_term n) (shift_term k) (shift_term E) (Var 0));
 [apply under;exact PN|apply under;exact PS|apply under;exact PW|eapply and_right;apply here|apply under;exact PH].
Defined.
End ArithmeticFixedEnvironmentShift.
Print Assumptions ArithmeticFixedEnvironmentShift.construct.
