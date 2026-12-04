(** Construct literal hereditary facts from finite-model closure, retaining
    every local bound, arithmetic guard and external original-model fact. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticSuccessorDeductions
  ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticHereditaryProgram ArithmeticHereditaryFacts.
Module ArithmeticHereditaryConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.
Definition instance G r j W R m T a op xs (E:nth_error program j=Some r)
  (HM:derives G (model W R m T (Succ W)))
  (HB:forall i,i<local_count (body r)->derives G (Le (a i) W))
  (HE:derives G (Eq (subst_term (assign (local_count (body r)) a) (ArithmeticHornProofs.ArithmeticHornProofs.head (body r))) (query op xs)))
  (HG:derives G (subst_formula (assign (local_count (body r)) a) (tests (body r))))
  (HP:derives G (values (predicate T (Succ W)) (map (subst_term (assign (local_count (body r)) a)) (recursive r))))
  (HX:derives G (values (predicate R m) (map (subst_term (assign (local_count (body r)) a)) (external r))))
  (HT:derives G (Le (query op xs) W)) : derives G (fact T (Succ W) op xs).
Proof. eapply ArithmeticRelativeHornConstruction.instance;[exact E|exact HM|exact HB|exact HE|exact HG|exact HP|exact HX|].
  apply successor_monotone,HT. Defined.
End ArithmeticHereditaryConstruction.
Print Assumptions ArithmeticHereditaryConstruction.instance.
