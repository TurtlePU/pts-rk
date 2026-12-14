(** Bounded table constructors used in the EA finite-collection induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticFormulaActions
  ArithmeticFormulaSubstitution ArithmeticDigitSubstitution ArithmeticSubstitutionComposition
  ArithmeticFiniteChoiceSyntax ArithmeticFiniteChoiceActions ArithmeticFiniteChoiceRows
  ArithmeticDigitBounds ArithmeticExponentLaws ArithmeticTableAppend.
Module ArithmeticFiniteChoiceConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticSubstitutionComposition.ArithmeticSubstitutionComposition ArithmeticFiniteChoiceSyntax.ArithmeticFiniteChoiceSyntax
  ArithmeticFiniteChoiceActions.ArithmeticFiniteChoiceActions ArithmeticFiniteChoiceRows.ArithmeticFiniteChoiceRows
  ArithmeticTableAppend.ArithmeticTableAppend.
Definition same_formula G A B (H:derives G A) (E:A=B) : derives G B.
Proof. rewrite <-E;exact H. Defined.
Definition introduce G R V n T
  (HT:derives G (Le (Succ T) (Exp (Mul (Succ V) n))))
  (HR:derives G (rows R T (Succ V) V n)) : derives G (collection R V n).
Proof.
  apply (ex_intro _ _ T);cbn [inst subst_formula subst_term replace_zero].
  rewrite rows_subst,insert2_inst;cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;[eapply transitive;[apply successor_right,reflexive|exact HT]|].
  apply and_intro;assumption.
Defined.
Definition empty G R V : derives G (collection R V Zero).
Proof. apply (introduce _ _ _ _ Zero);[apply ArithmeticDigitBounds.positive|apply ArithmeticStrongInduction.past_zero]. Defined.
Definition width G V x (H:derives G (Le x V)) : derives G (Le (Succ x) (Exp (Succ V))).
Proof.
  eapply transitive;[apply successor_monotone;exact H|].
  eapply transitive;[apply ArithmeticExponentLaws.lower|apply ArithmeticExponentLaws.step].
Defined.
Lemma fresh_value R n : value_at (insert2 (insert2 R)) (shift_term (shift_term n)) (Var 0)=
  rename_formula (lift_rename S) (subst_formula (lift_subst (replace_zero n)) R).
Proof.
  unfold value_at,insert2;rewrite !subst_rename_formula,!formula_comp,rename_subst_formula.
  apply subst_formula_ext;intros [|[|i]];cbn [lift_rename lift_subst subst_term replace_zero rename_term];
    try reflexivity;rewrite !rename_shift,!instantiate_shift_term;reflexivity.
Qed.
Definition extend G R V n (H:derives G (collection R V n))
  (HN:derives G (inst n (BEx (shift_term V) R))) : derives G (collection R V (Succ n)).
Proof.
  eapply ex_elim;[exact H|].
  match goal with |-derives (?A::?C) _=>
    pose proof (and_right _ _ _ (and_right _ _ _ (here C A))) as Hrows end.
  eapply ex_elim;[apply under;exact (renaming _ _ S HN)|].
  unfold shift_formula;rewrite !collection_rename;cbn [rename_term].
  match goal with |-derives ?C _=>change (derives C (collection (insert2 (insert2 R))
    (shift_term (shift_term V)) (Succ (shift_term (shift_term n))))) end.
  match goal with |-derives ?C _=>
    assert (HT:derives C (Le (Succ (Var 1))
      (Exp (Mul (Succ (shift_term (shift_term V))) (shift_term (shift_term n)))))) by
      (eapply and_left;eapply and_right;apply under,here);
    assert (HR:derives C (rows (insert2 (insert2 R)) (Var 1)
      (Succ (shift_term (shift_term V))) (shift_term (shift_term V)) (shift_term (shift_term n)))) by
      (pose proof (renaming _ _ S Hrows) as E;rewrite rows_rename in E;apply under;exact E);
    assert (HX:derives C (Le (Var 0) (shift_term (shift_term V)))) by
      (eapply same_formula;[eapply and_left;apply here|];
       cbn [rename_term subst_term lift_subst];rewrite !lift_shift,!instantiate_shift_term,!rename_shift;reflexivity) end.
  apply (introduce _ _ _ _ (append (Var 1) (Succ (shift_term (shift_term V)))
    (shift_term (shift_term n)) (Var 0))).
  - apply append_range;[exact HT|apply width;exact HX].
  - apply ArithmeticFiniteChoiceRows.extend;try assumption;[apply width;exact HX|].
    rewrite fresh_value;eapply and_right;apply here.
Defined.
End ArithmeticFiniteChoiceConstruction.
Print Assumptions ArithmeticFiniteChoiceConstruction.empty.
Print Assumptions ArithmeticFiniteChoiceConstruction.extend.
