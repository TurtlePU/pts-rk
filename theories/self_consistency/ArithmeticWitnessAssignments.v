(** Explicit bounded existential introduction for a finite assignment of
    local variables; ambient parameters remain unchanged. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution ArithmeticLocalAssignments.
Module ArithmeticWitnessAssignments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution
  ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Definition witnesses G k V A a (HB:forall i,i<k->derives G (Le (a i) V))
  (HA:derives G (subst_formula (assign k a) A)) : derives G (exists_block k V A).
Proof.
  rewrite <-(tail_formula k a (exists_block k V A)).
  apply ArithmeticBoundedBlockSubstitution.introduce.
  - intros i Hi;rewrite tail_term,assign_before by exact Hi;exact (HB i Hi).
  - exact HA.
Defined.
End ArithmeticWitnessAssignments.
Print Assumptions ArithmeticWitnessAssignments.witnesses.
