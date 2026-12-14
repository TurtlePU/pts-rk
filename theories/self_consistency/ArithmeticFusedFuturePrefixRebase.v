(** Restart the literal target prefix at the actual retained frame.
    Its root scope and output-table well-formedness are already established;
    no well-formedness in the older source table is asserted. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypedOffsetPrefix ArithmeticTypedOffsetPrefixRebase ArithmeticBinderPrefixes
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedLeaves.
Module ArithmeticFusedFuturePrefixRebase.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition current G s v (h:derives G (start s v)):
 derives G (ArithmeticTypedOffsetPrefix.state (target s) (depth v) (context v) Zero (context v)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))) as frame.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame)))) as prefix.
 eapply ArithmeticTypedOffsetPrefixRebase.initial.
 - field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h)))).
 - exact (ArithmeticFusedFutureGuardedLeaves.context_scope _ _ _ h).
 - eapply ArithmeticBinderPrefixes.first;[apply symmetry;field prefix|].
   field (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ prefix))).
Defined.
End ArithmeticFusedFuturePrefixRebase.
Print Assumptions ArithmeticFusedFuturePrefixRebase.current.
