(** Sound induction over the literal finite arithmetic table. The hypotheses
    are explicit clause laws; the invariant itself must be bounded. No native
    derivability or source soundness theorem is imported as an EA proof. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticStrongInduction ArithmeticTraceSyntax ArithmeticClauseFormula ArithmeticRowValidity
  ArithmeticEarlierValidity ArithmeticClauseInvariant ArithmeticClauseRenaming.
Module ArithmeticTableInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticRowValidity.ArithmeticRowValidity ArithmeticEarlierValidity.ArithmeticEarlierValidity
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Definition rows P T b n:=BAll n (Or (Eq (Var 0) (shift_term n))
  (functional (program_formula P (shift_term T) (shift_term b) (Var 0)))).
Definition property I T b n:=Imp (Le (Succ (Var 0)) (shift_term n))
  (valid (insert I) (shift_term T) (shift_term b) (Var 0)).
Lemma property_bounded I T b n : bounded I->bounded (property I T b n).
Proof. intro H;apply bounded_imp;[constructor|apply valid_bounded,rename_bounded,H]. Qed.
Lemma property_insert I T b n : rename_formula (lift_rename S) (property I T b n)=
  Imp (Le (Succ (Var 0)) (shift_term (shift_term n)))
    (valid (insert (insert I)) (shift_term (shift_term T)) (shift_term (shift_term b)) (Var 0)).
Proof. unfold property;cbn [rename_formula rename_term];rewrite valid_rename,insert_rename,!rename_shift;reflexivity. Qed.
Definition prior_from_past G I T b n (HP:derives G (past (property I T b n)))
  (HN:derives G (Le (Succ (Var 0)) (shift_term n))) :
  derives G (prior (insert I) (shift_term T) (shift_term b) (Var 0)).
Proof.
  pose proof (fresh_all G _ HP) as Hpast.
  change (derives (map shift_formula G) (Imp (Le (Var 0) (Var 1))
    (Imp (Le (Succ (Var 0)) (Var 1))
      (rename_formula (lift_rename S) (property I T b n))))) in Hpast.
  rewrite property_insert in Hpast.
  pose proof (renaming G _ S HN) as Hbound.
  apply all_intro,imp_intro,imp_intro.
  eapply imp_elim.
  - eapply imp_elim;[eapply imp_elim;[relax Hpast|apply under,here]|apply here].
  - eapply transitive;[apply successor_monotone,under,here|relax Hbound].
Defined.
Definition table_induction G I P T b n (HI:bounded I)
  (HL:derives G (program_law I P)) (HT:derives G (rows P T b n)) :
  derives G (prior I T b n).
Proof.
  assert (HP:derives G (All (property I T b n))).
  { apply course_of_values;[apply property_bounded;exact HI|].
    pose proof (fresh_all G _ HT) as Hrows.
    pose proof (renaming G _ S HL) as Hlaw;rewrite program_rename in Hlaw.
    apply all_intro,imp_intro,imp_intro.
    match goal with |-derives ?C _=>
      assert (Hprior:derives C (prior (insert I) (shift_term T) (shift_term b) (Var 0)))
        by (eapply prior_from_past;[apply under,here|apply here]) end.
    eapply or_elim.
    - eapply imp_elim;[relax Hrows|].
      eapply transitive;[apply successor_right,reflexive|apply here].
    - apply false_elim;eapply imp_elim;[apply successor_impossible|].
      eapply right_equality;[apply symmetry,here|apply under,here].
    - eapply program_apply;[apply under;exact Hprior|relax Hlaw|apply here]. }
  pose proof (fresh_all G _ HP) as Hvalid.
  apply all_intro,imp_intro,imp_intro;eapply imp_elim;[relax Hvalid|apply here].
Defined.
End ArithmeticTableInduction.
Print Assumptions ArithmeticTableInduction.table_induction.
