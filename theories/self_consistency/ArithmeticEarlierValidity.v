(** Earlier-row citations preserve a bounded invariant in the original table
    syntax. Both the strict index guard and the original digit are consumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticRowValidity
  ArithmeticTraceSyntax ArithmeticClauseFormula ArithmeticDomainSyntax ArithmeticFormulaSubstitution.
Module ArithmeticEarlierValidity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticRowValidity.ArithmeticRowValidity
  ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution.
Definition prior I T b i:=before (valid (insert I) (shift_term T) (shift_term b) (Var 0)) i.
Lemma prior_bounded I T b i : bounded I->bounded (prior I T b i).
Proof. intro H;apply bounded_all,bounded_imp;[constructor|apply valid_bounded,rename_bounded,H]. Qed.
Lemma insert_rename I f : rename_formula (lift_rename (lift_rename f)) (insert I)=
  insert (rename_formula (lift_rename f) I).
Proof. unfold insert;rewrite !rename_formula_comp;apply rename_formula_ext;intros [|i];reflexivity. Qed.
Lemma prior_rename I T b i f : rename_formula f (prior I T b i)=
  prior (rename_formula (lift_rename f) I) (rename_term f T) (rename_term f b) (rename_term f i).
Proof. unfold prior;rewrite before_rename,valid_rename,insert_rename,!rename_shift;reflexivity. Qed.
Definition use_earlier G I T b i t (H:derives G (prior I T b i))
  (K:derives G (functional (earlier T b i t))) : derives G (inst t I).
Proof.
  pose proof (fresh_all G _ H) as HP.
  eapply ex_elim;[exact K|].
  rewrite <-instantiate_shift.
  eapply retrieve.
  - eapply imp_elim;[eapply imp_elim;[relax HP|]|eapply and_left;apply here].
    eapply transitive;[apply successor_right,reflexive|eapply and_left;apply here].
  - eapply and_right;apply here.
Defined.
End ArithmeticEarlierValidity.
Print Assumptions ArithmeticEarlierValidity.prior_bounded.
Print Assumptions ArithmeticEarlierValidity.use_earlier.
