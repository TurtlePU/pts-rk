(** Literal sort leaves of shift and substitution, derived in EA from the
    actual finite checker model, with no supplied operation-function premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticConstructorInversion ArithmeticHornCases ArithmeticClauseArguments.
Module ArithmeticOperationLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticConstructorInversion.ArithmeticConstructorInversion ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments.
Definition shift_sort_value G W T n k a u (HL:derives G (model W T n))
  (HF:derives G (fact T n Shift [k;unary TSort a;u])) : derives G (Eq u (unary TSort a)).
Proof.
  eapply run;[|exact (shift_invert G TSort W T n k a u HL HF)].
  change (branches [shift_sort] G W T n (invoke Shift [k;unary TSort a;u]) (Eq u (unary TSort a))).
  split;[|exact tt].
  exact (copy_branch shift_sort G W T n Shift [Var 0;unary TSort (Var 1);unary TSort (Var 1)]
    [k;unary TSort a;u] 2 1 eq_refl eq_refl).
Defined.
Definition substitution_sort_value G W T n k v a u (HL:derives G (model W T n))
  (HF:derives G (fact T n Substitute [k;v;unary TSort a;u])) : derives G (Eq u (unary TSort a)).
Proof.
  eapply run;[|exact (substitution_invert G TSort W T n k v a u HL HF)].
  change (branches [subst_sort] G W T n (invoke Substitute [k;v;unary TSort a;u]) (Eq u (unary TSort a))).
  split;[|exact tt].
  exact (copy_branch subst_sort G W T n Substitute [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)]
    [k;v;unary TSort a;u] 3 2 eq_refl eq_refl).
Defined.
End ArithmeticOperationLeaves.
Print Assumptions ArithmeticOperationLeaves.shift_sort_value.
Print Assumptions ArithmeticOperationLeaves.substitution_sort_value.
