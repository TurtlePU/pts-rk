(** EA proof rules for strict bounded prefixes, with arbitrary parameterized
    row formulas. These rules do not assume a truth interpretation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
  ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticFormulaActions.
Module ArithmeticPrefixRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFormulaActions.ArithmeticFormulaActions.
Definition use_row G A n i (H:derives G (before A n)) (HI:derives G (Le (Succ i) n)) :
  derives G (inst i A).
Proof.
  pose proof (all_elim G _ i H) as D.
  cbn [inst before BAll subst_formula subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  eapply imp_elim;[eapply imp_elim;[exact D|]|exact HI].
  eapply ArithmeticOrderDeductions.transitive;[apply successor_right,reflexive|exact HI].
Defined.
Definition restrict G A n m (H:derives G (before A m)) (HN:derives G (Le n m)) :
  derives G (before A n).
Proof.
  pose proof (fresh_all G _ H) as D;pose proof (renaming _ _ S HN) as K.
  apply all_intro,imp_intro,imp_intro.
  eapply imp_elim;[eapply imp_elim;[relax D|]|].
  - eapply ArithmeticOrderDeductions.transitive;[apply under,here|relax K].
  - eapply ArithmeticOrderDeductions.transitive;[apply here|relax K].
Defined.
Definition advance G A n (H:derives G (before A n)) (HN:derives G (inst n A)) :
  derives G (before A (Succ n)).
Proof.
  pose proof (fresh_all G _ H) as D;pose proof (renaming _ _ S HN) as K.
  apply all_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _=>assert (HJ:derives C (Le (Var 0) (shift_term n)))
    by (apply reflects,here) end.
  eapply or_elim;[apply discrete;exact HJ| |].
  - rewrite <-(row_zero A),<-(inst_insert A 0).
    eapply eq_subst with (s:=shift_term n);[apply symmetry,here|].
    rewrite instantiate_shift;relax K.
  - eapply imp_elim;[eapply imp_elim;[relax D|apply under;exact HJ]|apply here].
Defined.
End ArithmeticPrefixRules.
Print Assumptions ArithmeticPrefixRules.use_row.
Print Assumptions ArithmeticPrefixRules.restrict.
Print Assumptions ArithmeticPrefixRules.advance.
