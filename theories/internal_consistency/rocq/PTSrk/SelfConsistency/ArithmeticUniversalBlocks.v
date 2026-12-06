(** Instantiate a bounded universal block by an actual finite assignment.
    This avoids separate hand-written elimination lemmas for changing worker
    parameters, while retaining every bound as an EA deduction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedBlockSubstitution ArithmeticLocalAssignments ArithmeticClauseRenaming ArithmeticGroundHornSyntax.
Module ArithmeticUniversalBlocks.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax.
Definition eliminate k : forall G V A s,
  (forall i,i<k->derives G (Le (s i) (subst_term (tail k s) V)))->
  derives G (subst_formula (tail k s) (alls k V A))->derives G (subst_formula s A).
Proof.
  induction k;intros G V A s HB HA;[exact HA|].
  cbn [alls BAll subst_formula] in HA.
  pose proof (all_elim G _ (s k) HA) as H.
  change (derives G (Imp
    (inst (s k) (Le (Var 0) (subst_term (lift_subst (tail (S k) s)) (shift_term V))))
    (inst (s k) (subst_formula (lift_subst (tail (S k) s)) (alls k (shift_term V) A))))) in H.
  rewrite bound_inst,body_inst,tail_cons in H.
  apply IHk with (V:=shift_term V).
  - intros i Hi;rewrite tail_shift;apply HB;lia.
  - eapply imp_elim;[exact H|apply HB;lia].
Defined.
Definition assigned k G V A a
  (HB:forall i,i<k->derives G (Le (a i) V)) (HA:derives G (alls k V A)) :
  derives G (subst_formula (assign k a) A).
Proof. apply (eliminate k G V A (assign k a)).
  - intros i Hi;rewrite assign_before,tail_term by exact Hi;apply HB,Hi.
  - rewrite tail_formula;exact HA.
Defined.
Lemma block_subst k : forall V A s,subst_formula s (alls k V A)=
  alls k (subst_term s V) (subst_formula (lifts k s) A).
Proof. induction k;intros;cbn [alls BAll subst_formula lifts];[reflexivity|].
  rewrite IHk,lift_shift;reflexivity. Qed.
End ArithmeticUniversalBlocks.
Print Assumptions ArithmeticUniversalBlocks.eliminate.
Print Assumptions ArithmeticUniversalBlocks.assigned.
