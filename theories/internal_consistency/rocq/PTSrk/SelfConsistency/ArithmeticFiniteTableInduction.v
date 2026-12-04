(** Least-relation induction through actual finite truth tables. This form
    lets clause proofs reuse guarded table inversion; each concrete property
    must still prove that its own truth table is closed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticEarlierValidity ArithmeticFiniteComprehension
  ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax
  ArithmeticFiniteLeastRelation ArithmeticFiniteRelationInduction.
Module ArithmeticFiniteTableInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSets.ArithmeticFiniteSets
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
  ArithmeticFiniteRelationInduction.ArithmeticFiniteRelationInduction.
Definition table_closed p I n:=BAll (capacity n)
  (Imp (realizes (ArithmeticInductionSyntax.insert I) (Var 0) (shift_term n))
    (closed (ArithmeticPositiveActions.insert p) (Var 0) (shift_term n))).
Lemma table_closed_rename p I n f : rename_formula f (table_closed p I n)=
  table_closed (ArithmeticPositiveSyntax.rename (lift_rename f) p)
    (rename_formula (lift_rename f) I) (rename_term f n).
Proof.
  unfold table_closed;cbn [BAll rename_formula rename_term].
  rewrite realizes_rename,closed_rename,
    ArithmeticEarlierValidity.insert_rename,ArithmeticPositiveActions.insert_rename,!rename_shift;reflexivity.
Qed.
Definition induction G p I L n (HI:bounded I) (HL:derives G (least p L n))
  (HC:derives G (table_closed p I n)) : derives G (invariant I L n).
Proof.
  pose proof (renaming _ _ S HL) as Hleast;rewrite least_rename in Hleast.
  pose proof (fresh_all G _ HC) as Hclosed.
  eapply ex_elim;[exact (separation G I n HI)|].
  unfold shift_formula;rewrite invariant_rename.
  eapply below_truth.
  - eapply and_right;apply here.
  - eapply below_included;[apply under;exact Hleast|eapply and_left;apply here|].
    eapply imp_elim;[eapply imp_elim;[apply under;exact Hclosed|eapply and_left;apply here]|eapply and_right;apply here].
Defined.
End ArithmeticFiniteTableInduction.
Print Assumptions ArithmeticFiniteTableInduction.induction.
