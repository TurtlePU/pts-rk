(** Closed beta return cases. A neutral return creates no lambda demand,
    and a grade-zero uniform row cannot carry a lambda at its root. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedReturnPrices.
Module ArithmeticDevelopedReturnCases.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation compares:=ArithmeticDevelopedReturnPrices.compares.
Theorem nonlambda G Q p d n u a t l g (H:derives G(Not(shape true t))):compares G Q p d n u a t l g.
Proof.
 intros J f i j m bi bj query K k A B al bl ag bg dom ah bh more eq v.
 pose proof(m _ H)as nf;unfold Not in nf;cbn [rename_formula] in nf;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in nf.
 pose proof(more _ nf)as nf';cbn [rename_formula]in nf';rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in nf'.
 apply false_elim;eapply imp_elim;[exact nf'|eapply ArithmeticFusedOccurrenceCopyHead.shape_at;exact eq].
Qed.
Theorem zero G Q p d n u a t l:compares G Q p d n u a t l Zero.
Proof.
 intros J f i j m bi bj query K k A B al bl ag bg dom ah bh more eq v.
 pose(bound:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ v))))).
 apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|eapply forward;[apply arithmetic,order_zero|exact bound]].
Qed.
End ArithmeticDevelopedReturnCases.
Print Assumptions ArithmeticDevelopedReturnCases.nonlambda.
Print Assumptions ArithmeticDevelopedReturnCases.zero.
