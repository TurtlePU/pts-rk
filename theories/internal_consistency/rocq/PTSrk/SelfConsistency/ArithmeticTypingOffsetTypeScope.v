(** The original type-scope guard is derived from origin typing. The
    auxiliary normality model is constructed internally and eliminated. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedModelExistence
 ArithmeticDomainDeductions ArithmeticNormalCallBounds ArithmeticTypingScopes ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin.
Module ArithmeticTypingOffsetTypeScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin.ArithmeticTypingOffsetOrigin.
Definition normal_limit P:=both_head (Add (src_bound P) (src_bound P)) (Add (src_bound P) (src_bound P)).
Lemma normal_limit_rename P f : rename_term f (normal_limit P)=normal_limit (rename_parameters f P).
Proof. unfold normal_limit;rewrite both_rename;reflexivity. Qed.
Definition with_normal_model G P n D t A U
 (HP:derives G (conditions P)) (HT:derives G (origin P n D t A))
 (HU:derives G (ArithmeticNormalizedFacts.model (normal_limit P) (scope_table P)
  (Succ (scope_bound P)) U (Succ (normal_limit P)))) : derives G (type_scope P n A).
Proof.
 apply (scope_input_fact G P Scope [n;A] HP).
 eapply and_right, and_right.
 exact (ArithmeticTypingScopes.typing_scopes G (src_bound P) (src_bound P) (scope_bound P)
 (normal_limit P) (src_original P) (scope_table P) (src_aux P) U n D t A
 (typing_scope_capacity G P HP) (reflexive G (normal_limit P))
 (source_original G P HP) (scope_original G P HP) (source_auxiliary G P HP) HU HT).
Defined.
Definition derive G P n D t A (HP:derives G (conditions P))
 (HT:derives G (origin P n D t A)) : derives G (type_scope P n A).
Proof.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite conditions_rename in PHP.
 pose proof (renaming _ _ Datatypes.S HT) as PHT;rewrite origin_rename in PHT.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (normal_limit P) (scope_table P)
  (Succ (scope_bound P)) (Succ (normal_limit P))) as HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite type_scope_rename.
 eapply (with_normal_model _ (rename_parameters Datatypes.S P));[relax PHP|relax PHT|].
 rewrite <-(normal_limit_rename P Datatypes.S);eapply and_right;apply here.
Defined.
End ArithmeticTypingOffsetTypeScope.
Print Assumptions ArithmeticTypingOffsetTypeScope.derive.
