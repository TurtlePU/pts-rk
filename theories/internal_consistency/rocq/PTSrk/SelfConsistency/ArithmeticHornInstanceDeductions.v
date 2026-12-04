(** Literal finite Horn-clause instances are constructed from their bounded
    locals, original guards and finite-relation premises. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticLogicalDeductions ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution ArithmeticClauseAssignments
  ArithmeticPositiveSyntax ArithmeticBoundedHornOperator ArithmeticHornInstanceSyntax.
Module ArithmeticHornInstanceDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax.
Definition clause_instance G c V T n h
  (HB:forall i,i<local_count c->derives G (Le (Var i) V))
  (HE:derives G (Eq (head c) h)) (HG:derives G (tests c))
  (HP:derives G (values (predicate T n) (premises c))) :
  derives G (inst h (formula_of (clause_operator (shift_term V) c) (shift_term T) (shift_term n))).
Proof.
  unfold clause_operator;rewrite witnesses_formula;unfold inst.
  change (derives G (subst_formula (cons h Var)
    (exists_block (local_count c) (shift_term V)
      (formula_of (Both (Guard (Eq (head c) (Var (local_count c))))
        (Both (Guard (tests c)) (references (premises c))))
        (up (local_count c) (shift_term T)) (up (local_count c) (shift_term n)))))).
  rewrite <-(extend_tail (local_count c) (cons h Var)).
  apply ArithmeticBoundedBlockSubstitution.introduce.
  - intros i Hi;rewrite extend_before by exact Hi;rewrite extend_tail_term,cons_shift;apply HB,Hi.
  - rewrite clause_assignment;apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
End ArithmeticHornInstanceDeductions.
Print Assumptions ArithmeticHornInstanceDeductions.clause_instance.
