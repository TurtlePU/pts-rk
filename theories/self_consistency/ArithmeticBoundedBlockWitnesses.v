(** A block of bounded fresh variables can serve as its own existential
    witness block. This is an explicit derivation in the original EA calculus. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.
Module ArithmeticBoundedBlockWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition self_witness k : forall V G A,derives (context k V G) A->
  derives (context k V G) (raise k (exists_block k V A)).
Proof.
  induction k;intros V G A H.
  - rewrite raise_zero;exact H.
  - cbn [context exists_block] in *.
    pose (B:=exists_block k (shift_term V) A).
    assert (D:derives (Le (Var 0) (shift_term V)::map shift_formula G)
      (Imp B (shift_formula (BEx V B)))).
    { apply imp_intro,fresh_exists,and_intro;[apply under,here|apply here]. }
    pose proof (push k (shift_term V) _ _ D) as K.
    unfold raise in K;cbn [rename_formula] in K.
    rewrite <-raise_next;eapply imp_elim;[exact K|apply IHk;exact H].
Defined.
End ArithmeticBoundedBlockWitnesses.
Print Assumptions ArithmeticBoundedBlockWitnesses.self_witness.
