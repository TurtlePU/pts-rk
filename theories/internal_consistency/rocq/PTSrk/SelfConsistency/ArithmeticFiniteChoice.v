(** EA bounded finite collection with the literal digit encoding. Every row
    witness is bounded by V and the entire table is below 2^((V+1)*n).
    No unbounded collection or standard-model truth principle is used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax
  ArithmeticPrefixRules ArithmeticFiniteChoiceSyntax ArithmeticFiniteChoiceConstruction.
Module ArithmeticFiniteChoice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFiniteChoiceSyntax.ArithmeticFiniteChoiceSyntax.
Definition total_all R V (HR:bounded R) : derives [] (All
  (Imp (offers (insert2 R) (shift_term V) (Var 0))
    (collection (insert2 R) (shift_term V) (Var 0)))).
Proof.
  apply induct.
  - apply bounded_imp;[apply offers_bounded|apply collection_bounded];apply rename_bounded;exact HR.
  - cbn [inst subst_formula];rewrite offers_subst,collection_subst,insert2_inst,!instantiate_shift_term.
    cbn [subst_term replace_zero];apply imp_intro,ArithmeticFiniteChoiceConstruction.empty.
  - apply all_intro,imp_intro;cbn [subst_formula];rewrite offers_subst,collection_subst,insert2_next,!next_shift.
    cbn [subst_term next_subst];apply imp_intro,ArithmeticFiniteChoiceConstruction.extend.
    + eapply imp_elim;[apply under,here|].
      apply ArithmeticPrefixRules.restrict with (m:=Succ (Var 0));[apply here|apply successor_right,reflexive].
    + apply ArithmeticPrefixRules.use_row with (n:=Succ (Var 0));[apply here|apply reflexive].
Defined.
Definition total G R V n (HR:bounded R) (H:derives G (offers R V n)) :
  derives G (collection R V n).
Proof.
  pose proof (all_elim G _ n (closed G _ (total_all R V HR))) as D.
  cbn [inst subst_formula] in D;rewrite offers_subst,collection_subst,insert2_inst,!instantiate_shift_term in D.
  cbn [subst_term replace_zero] in D;exact (imp_elim _ _ _ D H).
Defined.
Definition finite_collection R V n (HR:bounded R) :
  derives [] (Imp (offers R V n) (collection R V n)).
Proof. apply imp_intro;apply total;[exact HR|apply here]. Defined.
End ArithmeticFiniteChoice.
Print Assumptions ArithmeticFiniteChoice.total.
Print Assumptions ArithmeticFiniteChoice.finite_collection.
