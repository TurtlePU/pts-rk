(** Actual bounded universal instantiation by an arbitrary finite assignment.
    All argument bounds are deductions, not native satisfaction hypotheses. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticFormulaSubstitution ArithmeticDomainSyntax ArithmeticFormulaActions
  ArithmeticSubstitutionComposition ArithmeticDigitSubstitution ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution.
Module ArithmeticBoundedBlockElimination.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticDomainSyntax.ArithmeticDomainSyntax
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticSubstitutionComposition.ArithmeticSubstitutionComposition
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution.
Definition eliminate k : forall G V A s,
  (forall i,i<k->derives G (Le (s i) (subst_term (tail k s) V)))->
  derives G (subst_formula (tail k s) (alls k V A))->derives G (subst_formula s A).
Proof.
  induction k;intros G V A s HB HA;[exact HA|].
  cbn [alls BAll subst_formula] in HA.
  pose proof (all_elim G _ (s k) HA) as D.
  change (derives G (Imp
    (inst (s k) (Le (Var 0) (subst_term (lift_subst (tail (S k) s)) (shift_term V))))
    (inst (s k) (subst_formula (lift_subst (tail (S k) s)) (alls k (shift_term V) A))))) in D.
  rewrite bound_inst,body_inst,tail_cons in D.
  eapply IHk;[|eapply imp_elim;[exact D|apply HB;lia]].
  intros i Hi;rewrite tail_shift;apply HB;lia.
Defined.
End ArithmeticBoundedBlockElimination.
Print Assumptions ArithmeticBoundedBlockElimination.eliminate.
