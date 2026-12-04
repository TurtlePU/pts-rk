(** Project literal arguments, tests, recursive premises and original syntax
    premises without dropping either table's carrier guard. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticCallArguments ArithmeticArgumentPruning
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax
  ArithmeticCheckerFacts ArithmeticClauseArguments ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.
Module ArithmeticRelativeHornArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions.
Definition argument G r R m T n op args qs i (EH:head (body r)=invoke op args)
  (H:derives G (matrix r R m T n (invoke op qs))) :
  derives G (Eq (nth i args Zero) (up (local_count (body r)) (nth i qs Zero))).
Proof.
  pose proof (and_left _ _ _ H) as HE;change (derives G (Eq (head (body r)) (up (local_count (body r)) (invoke op qs)))) in HE.
  rewrite EH in HE;unfold up in HE;rewrite invoke_rename in HE.
  pose proof (ArithmeticCallArguments.argument G op op args _ i HE) as D.
  rewrite ArithmeticArgumentPruning.nth_rename in D;exact D.
Defined.
Definition tests G r R m T n t (H:derives G (matrix r R m T n t)) : derives G (ArithmeticClauseInvariant.tests (body r)).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition recursive_premise G r R m T n t j op args (HJ:j<length (recursive r))
  (HE:nth j (recursive r) Zero=invoke op args) (H:derives G (matrix r R m T n t)) :
  derives G (fact (up (local_count (body r)) T) (up (local_count (body r)) n) op args).
Proof.
  pose proof (value_nth (recursive r) G (predicate (up (local_count (body r)) T) (up (local_count (body r)) n)) j HJ
    (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H)))) as D.
  rewrite HE,predicate_inst in D;exact D.
Defined.
Definition external_premise G r R m T n t j op args (HJ:j<length (external r))
  (HE:nth j (external r) Zero=invoke op args) (H:derives G (matrix r R m T n t)) :
  derives G (fact (up (local_count (body r)) R) (up (local_count (body r)) m) op args).
Proof.
  pose proof (value_nth (external r) G (predicate (up (local_count (body r)) R) (up (local_count (body r)) m)) j HJ
    (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))) as D.
  rewrite HE,predicate_inst in D;exact D.
Defined.
End ArithmeticRelativeHornArguments.
Print Assumptions ArithmeticRelativeHornArguments.argument.
Print Assumptions ArithmeticRelativeHornArguments.recursive_premise.
Print Assumptions ArithmeticRelativeHornArguments.external_premise.
