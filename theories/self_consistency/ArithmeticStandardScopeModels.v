(** Construct the original syntax table needed for standard-source scope.
    The returned scope is derived from the accepted target, not assumed in
    the table's existence premise. All bounds are explicit arithmetic terms. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticOriginalModelExistence
 ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticAuxiliaryScope
 ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticReadbackScopeBounds ArithmeticStandardScopes.
Module ArithmeticStandardScopeModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution
 ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax.
Definition limit B N P:=Add (ArithmeticReadbackScopeBounds.limit B N) (ArithmeticReadbackScopeBounds.limit Zero P).
Lemma limit_rename B N P f : rename_term f (limit B N P)=limit (rename_term f B) (rename_term f N) (rename_term f P).
Proof. unfold limit;cbn [rename_term];rewrite !ArithmeticReadbackScopeBounds.limit_rename;reflexivity. Qed.
Lemma limit_subst B N P f : subst_term f (limit B N P)=limit (subst_term f B) (subst_term f N) (subst_term f P).
Proof. unfold limit;cbn [subst_term];rewrite !ArithmeticReadbackScopeBounds.limit_subst;reflexivity. Qed.
Definition point B N P n t U:=And (model (limit B N P) U (Succ (limit B N P)))
 (fact U (Succ (limit B N P)) Scope [n;t]).
Definition package B N P n t:=BEx (capacity (Succ (limit B N P)))
 (point (shift_term B) (shift_term N) (shift_term P) (shift_term n) (shift_term t) (Var 0)).
Lemma point_bounded B N P n t U : bounded (point B N P n t U).
Proof. apply bounded_and;[apply original_model_bounded|apply fact_bounded]. Qed.
Lemma package_bounded B N P n t : bounded (package B N P n t).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename B N P n t U f : rename_formula f (point B N P n t U)=
 point (rename_term f B) (rename_term f N) (rename_term f P) (rename_term f n) (rename_term f t) (rename_term f U).
Proof. unfold point;cbn [rename_formula];rewrite model_rename,fact_rename;cbn [map rename_term];rewrite !limit_rename;reflexivity. Qed.
Lemma point_subst B N P n t U f : subst_formula f (point B N P n t U)=
 point (subst_term f B) (subst_term f N) (subst_term f P) (subst_term f n) (subst_term f t) (subst_term f U).
Proof. unfold point;cbn [subst_formula];rewrite original_model_subst,fact_subst;cbn [map subst_term];rewrite !limit_subst;reflexivity. Qed.
Lemma package_rename B N P n t f : rename_formula f (package B N P n t)=
 package (rename_term f B) (rename_term f N) (rename_term f P) (rename_term f n) (rename_term f t).
Proof. unfold package,BEx,capacity;cbn [rename_formula rename_term];rewrite point_rename;
 cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Definition introduce G B N P n t U
 (HB:derives G (Le U (capacity (Succ (limit B N P)))))
 (HM:derives G (model (limit B N P) U (Succ (limit B N P))))
 (HF:derives G (fact U (Succ (limit B N P)) Scope [n;t])) : derives G (package B N P n t).
Proof.
 apply (ex_intro _ _ U);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact HB|apply and_intro;assumption].
Defined.
Definition normal_source_scope G normal V S P H N T B R U n t j u
 (MR:derives G (model B R (Succ B))) (MU:derives G (model (limit B N P) U (Succ (limit B N P))))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ P) S))
 (HF:derives G (ArithmeticStandardProgram.fact V S n t j u))
 (HN:derives G (ArithmeticNormalizedFacts.fact T (Succ N) (normal_op normal) [n;u])) :
 derives G (fact U (Succ (limit B N P)) Scope [n;t]).
Proof.
 eapply ArithmeticStandardScopes.source_scope;
 [exact MR|exact MU|exact MT|exact MH|exact MS|apply extend_right|apply extend_left|exact HF|].
 eapply ArithmeticAuxiliaryScope.normal_scope;
 [eapply ArithmeticReadbackScopeBounds.source_capacity;apply extend_right|exact MR|exact MU|exact MT|exact HN|].
 eapply ArithmeticReadbackScopeBounds.field_head;[apply extend_right|apply reflects|apply reflects];
 first [exact (field_bound G T (Succ N) (ArithmeticNormalizedProgram.slot (normal_op normal)) [n;u] 0 HN)
 |exact (field_bound G T (Succ N) (ArithmeticNormalizedProgram.slot (normal_op normal)) [n;u] 1 HN)].
Defined.
Definition construct G normal V S P H N T B R n t j u
 (MR:derives G (model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ P) S))
 (HF:derives G (ArithmeticStandardProgram.fact V S n t j u))
 (HN:derives G (ArithmeticNormalizedFacts.fact T (Succ N) (normal_op normal) [n;u])) :
 derives G (package B N P n t).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (renaming _ _ Datatypes.S MH) as PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticStandardProgram.model_rename in PS.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticStandardProgram.fact_rename in PF.
 pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite ArithmeticNormalizedFacts.fact_rename in PN;cbn [map rename_term] in PN.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (limit B N P) (Succ (limit B N P)))|].
 unfold shift_formula;rewrite package_rename;cbn [rename_term].
 eapply introduce.
 - eapply and_left;apply here.
 - eapply and_right;apply here.
 - eapply normal_source_scope;
   [apply under;exact PR|eapply and_right;apply here|apply under;exact PT|apply under;exact PH|
    apply under;exact PS|apply under;exact PF|apply under;exact PN].
Defined.
End ArithmeticStandardScopeModels.
Print Assumptions ArithmeticStandardScopeModels.normal_source_scope.
Print Assumptions ArithmeticStandardScopeModels.construct.
