(** Sort leaves of annotated Shift/Substitute interchange. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticOperationLeaves.
Module ArithmeticInterchangeSort.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport.
Definition sort_square G W T j k u v a s x h y (HM:derives G (model W T (Succ W)))
  (HS:derives G (fact T (Succ W) Substitute [j;u;unary TSort a;s]))
  (HX:derives G (fact T (Succ W) Shift [k;s;x]))
  (HH:derives G (fact T (Succ W) Shift [Succ k;unary TSort a;h]))
  (HY:derives G (fact T (Succ W) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose proof (ArithmeticOperationLeaves.substitution_sort_value G W T (Succ W) j u a s HM HS) as ES.
  pose proof (ArithmeticOperationLeaves.shift_sort_value G W T (Succ W) (Succ k) a h HM HH) as EH.
  eapply ArithmeticEquality.transitivity.
  - eapply ArithmeticOperationLeaves.shift_sort_value;[exact HM|].
    eapply transport;[|exact HX].
    split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]].
  - apply symmetry;eapply ArithmeticOperationLeaves.substitution_sort_value;[exact HM|].
    eapply transport;[|exact HY].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EH|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticInterchangeSort.
Print Assumptions ArithmeticInterchangeSort.sort_square.
