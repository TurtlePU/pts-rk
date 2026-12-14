(** Recover original source-output scope in a model polynomial in the
    actual source-worker fields. The normality helper is constructed and
    eliminated; its carrier does not enter the destination data bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticCallSyntax
 ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOriginalModelExistence
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormal ArithmeticWorkerSourceScope ArithmeticScopePolynomialRecovery.
Module ArithmeticPolynomialWorkerScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Definition capacity C:=ArithmeticScopePolynomialRecovery.capacity (invoke Scope [C;C]).
Lemma capacity_rename C f : rename_term f (capacity C)=capacity (rename_term f C).
Proof. unfold capacity;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,invoke_rename;reflexivity. Qed.
Lemma capacity_subst C f : subst_term f (capacity C)=capacity (subst_term f C).
Proof. unfold capacity;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,invoke_subst;reflexivity. Qed.
Definition from_model G P C B R H n t
 (MP:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (MH:derives G (model (ArithmeticWorkerSourceScope.limit P) H (Succ (ArithmeticWorkerSourceScope.limit P))))
 (CB:derives G (Le (capacity C) B)) (BN:derives G (Le n C)) (BT:derives G (Le t C))
 (HN:derives G (normal P n t)) : derives G (fact R (Succ B) Scope [n;t]).
Proof.
 eapply ArithmeticScopePolynomialRecovery.recover;[exact MH|exact MR|exact CB| |].
 - eapply ArithmeticWorkerSourceScope.from_normal;[exact MP|exact MH|apply extend_right|apply extend_left|exact HN].
 - apply pair_monotone;[apply reflexive|apply pair_monotone;[exact BN|apply pair_monotone;[exact BT|apply reflexive]]].
Defined.
Definition from_normal G P C B R n t
 (MP:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (CB:derives G (Le (capacity C) B)) (BN:derives G (Le n C)) (BT:derives G (Le t C))
 (HN:derives G (normal P n t)) : derives G (fact R (Succ B) Scope [n;t]).
Proof.
 pose proof (renaming _ _ S MP) as PP;rewrite conditions_rename in PP.
 pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ S CB) as PB;cbn [rename_formula] in PB;rewrite capacity_rename in PB.
 pose proof (renaming _ _ S BN) as PN;cbn [rename_formula] in PN.
 pose proof (renaming _ _ S BT) as PT;cbn [rename_formula] in PT.
 pose proof (renaming _ _ S HN) as PH;rewrite normal_rename in PH.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (ArithmeticWorkerSourceScope.limit P) (Succ (ArithmeticWorkerSourceScope.limit P)))|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 eapply from_model;[relax PP|relax PR| |relax PB|relax PN|relax PT|relax PH].
 rewrite <-ArithmeticWorkerSourceScope.limit_rename;cbn [rename_term];eapply and_right;apply here.
Defined.
Definition replacement G P B R r n E t v
 (MP:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (CB:derives G (Le (capacity (worker_bound P)) B))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
 (HE:derives G (environment P n E)) : derives G (fact R (Succ B) Scope [n;v]).
Proof.
 eapply from_normal;[exact MP|exact MR|exact CB| | |exact (ArithmeticHereditaryNormal.replace_normal G P r n E t v MP HF HE)].
 - apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) (slot Replace) _ 1 HF).
 - apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) (slot Replace) _ 4 HF).
Defined.
Definition application G P B R r n f u v
 (MP:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (CB:derives G (Le (capacity (worker_bound P)) B))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;f;u;v]))
 (NF:derives G (normal P n f)) (NU:derives G (normal P n u)) : derives G (fact R (Succ B) Scope [n;v]).
Proof.
 eapply from_normal;[exact MP|exact MR|exact CB| | |exact (ArithmeticHereditaryNormal.apply_normal G P r n f u v MP HF NF NU)].
 - apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) (slot Apply) _ 1 HF).
 - apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) (slot Apply) _ 4 HF).
Defined.
End ArithmeticPolynomialWorkerScope.
Print Assumptions ArithmeticPolynomialWorkerScope.from_normal.
Print Assumptions ArithmeticPolynomialWorkerScope.replacement.
Print Assumptions ArithmeticPolynomialWorkerScope.application.
