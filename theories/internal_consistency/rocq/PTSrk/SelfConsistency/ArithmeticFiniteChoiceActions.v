(** Renaming identities for bounded witness collection. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality
  ArithmeticFormulaSubstitution ArithmeticDomainSyntax ArithmeticFiniteChoiceSyntax ArithmeticSubstitutionComposition.
Module ArithmeticFiniteChoiceActions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticDomainSyntax.ArithmeticDomainSyntax
  ArithmeticFiniteChoiceSyntax.ArithmeticFiniteChoiceSyntax ArithmeticSubstitutionComposition.ArithmeticSubstitutionComposition.
Lemma lifted_variables R f : subst_formula (lift_subst (lift_subst (fun i=>Var (f i)))) R=
  rename_formula (lift_rename (lift_rename f)) R.
Proof.
  rewrite <-variables_substitution;apply subst_formula_ext;intros [|[|i]];reflexivity.
Qed.
Lemma collection_rename R V n f : rename_formula f (collection R V n)=
  collection (rename_formula (lift_rename (lift_rename f)) R) (rename_term f V) (rename_term f n).
Proof. rewrite <-variables_substitution,collection_subst,lifted_variables,!term_variables;reflexivity. Qed.
Lemma rows_rename R T b V n f : rename_formula f (rows R T b V n)=
  rows (rename_formula (lift_rename (lift_rename f)) R)
    (rename_term f T) (rename_term f b) (rename_term f V) (rename_term f n).
Proof. rewrite <-variables_substitution,rows_subst,lifted_variables,!term_variables;reflexivity. Qed.
Lemma offers_rename R V n f : rename_formula f (offers R V n)=
  offers (rename_formula (lift_rename (lift_rename f)) R) (rename_term f V) (rename_term f n).
Proof. rewrite <-variables_substitution,offers_subst,lifted_variables,!term_variables;reflexivity. Qed.
End ArithmeticFiniteChoiceActions.
Print Assumptions ArithmeticFiniteChoiceActions.collection_rename.
