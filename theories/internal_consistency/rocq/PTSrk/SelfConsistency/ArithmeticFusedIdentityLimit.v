(** A concrete identity observed in the worker has the elementary code bound
    from its length, including when the observing model is much larger. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticFormulaActions ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticVariableListBounds ArithmeticVariableEnvironmentProgram ArithmeticElementaryIdentitySyntax
 ArithmeticElementaryIdentityTotality ArithmeticIdentityEnvironmentFunctionality.
Module ArithmeticFusedIdentityLimit.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition bound n:=Exp (ArithmeticVariableListBounds.exponent n n).
Lemma bound_rename n f : rename_term f (bound n)=bound (rename_term f n).
Proof. unfold bound;cbn [rename_term];rewrite ArithmeticVariableListBounds.exponent_rename;reflexivity. Qed.
Lemma bound_subst n f : subst_term f (bound n)=bound (subst_term f n).
Proof. unfold bound;cbn [subst_term];rewrite ArithmeticVariableListBounds.exponent_subst;reflexivity. Qed.
Definition from_model G W R T S n E (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
 (MS:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) S (Succ W)))
 (HC:derives G (Le (ArithmeticVariableListBounds.limit n) W))
 (HI:derives G (ArithmeticHereditaryFacts.fact T (Succ W) ArithmeticHereditaryProgram.Identity [n;E])) :
 derives G (Le E (bound n)).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite ArithmeticHereditaryFacts.fact_rename in PI;cbn [map rename_term] in PI.
 eapply ex_elim;[exact (ArithmeticElementaryIdentityTotality.identity_at G n W R T S n MR MT MS HC (reflexive G n))|].
 unfold shift_formula;cbn [rename_formula];rewrite bound_rename.
 eapply left_equality;[eapply ArithmeticIdentityEnvironmentFunctionality.identity_unique;
 [apply under;exact PR|apply under;exact PT|eapply and_right;eapply and_right;apply here|apply under;exact PI]|].
 match goal with |-derives (?F :: ?C) _=>pose proof (and_left _ _ _ (here C F)) as PB end.
 unfold shift_term in PB;cbn [rename_term] in PB;rewrite ArithmeticVariableListBounds.exponent_rename in PB;exact PB.
Defined.
Definition identity_bound G W R T n E (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
 (HC:derives G (Le (ArithmeticVariableListBounds.limit n) W))
 (HI:derives G (ArithmeticHereditaryFacts.fact T (Succ W) ArithmeticHereditaryProgram.Identity [n;E])) :
 derives G (Le E (bound n)).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite ArithmeticVariableListBounds.limit_rename in PC.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite ArithmeticHereditaryFacts.fact_rename in PI;cbn [map rename_term] in PI.
 eapply ex_elim;[exact (ArithmeticVariableEnvironmentProgram.exists_model G W R (Succ W) (Succ W))|].
 unfold shift_formula;cbn [rename_formula];rewrite bound_rename.
 eapply (from_model _ _ _ _ (Var 0));[relax PR|relax PT|eapply and_right;apply here|relax PC|relax PI].
Defined.
End ArithmeticFusedIdentityLimit.
Print Assumptions ArithmeticFusedIdentityLimit.identity_bound.
