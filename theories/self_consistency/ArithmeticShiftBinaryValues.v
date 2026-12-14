(** Actual EA determination of a recursive Shift output from its two child
    operations. Child functionality is discharged by smaller-code induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCallArguments ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticShiftFunctionSyntax.
Module ArithmeticShiftBinaryValues.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallArguments.ArithmeticCallArguments
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticShiftFunctionSyntax.ArithmeticShiftFunctionSyntax.
Definition node_output G q W T k a b a' b' u (HL:derives G (model W T (Succ W)))
  (HA:derives G (at_code W T (Succ W) a)) (HB:derives G (at_code W T (Succ W) b))
  (HF:derives G (fact T (Succ W) Shift [k;a;a']))
  (HK:derives G (fact T (Succ W) Shift [next q k;b;b']))
  (HU:derives G (fact T (Succ W) Shift [k;binary (tag q) a b;u])) :
  derives G (Eq u (binary (tag q) a' b')).
Proof.
  eapply run;[|exact (invert G q W T (Succ W) k a b u HL HU)].
  split;[|exact tt].
  unfold branch;rewrite local_size;unfold raise;cbn [rename_formula];rewrite binary_rename.
  pose proof (push 5 W G _ HA) as Hleft;unfold raise in Hleft;rewrite at_rename in Hleft.
  pose proof (push 5 W G _ HB) as Hright;unfold raise in Hright;rewrite at_rename in Hright.
  pose proof (push 5 W G _ HF) as Hfirst;unfold raise in Hfirst;rewrite fact_rename in Hfirst;cbn [map] in Hfirst.
  pose proof (push 5 W G _ HK) as Hsecond;unfold raise in Hsecond;rewrite fact_rename in Hsecond;cbn [map] in Hsecond.
  rewrite next_rename in Hsecond.
  match goal with |-derives ?C _ =>
    pose proof (argument C (clause q) T (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)]
      [k;binary (tag q) a b;u] 0 (head_exact q) (here _ _)) as Hcut;
    pose proof (argument C (clause q) T (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)]
      [k;binary (tag q) a b;u] 1 (head_exact q) (here _ _)) as Hinput;
    pose proof (argument C (clause q) T (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)]
      [k;binary (tag q) a b;u] 2 (head_exact q) (here _ _)) as Houtput;
    pose proof (first_premise C q T (Succ W) (invoke Shift [k;binary (tag q) a b;u]) (here _ _)) as Hchild1;
    pose proof (second_premise C q T (Succ W) (invoke Shift [k;binary (tag q) a b;u]) (here _ _)) as Hchild2
  end.
  rewrite local_size in Hcut,Hinput,Houtput;cbn [nth] in Hcut,Hinput,Houtput.
  unfold up in Hinput;rewrite binary_rename in Hinput.
  match goal with |-derives ?C _ =>
    assert (Hf1:derives C (fact (up 5 T) (Succ (up 5 W)) Shift [up 5 k;up 5 a;Var 3]))
      by (eapply three_equal;[exact Hcut|eapply binary_first;exact Hinput|apply eq_reflexivity|exact Hchild1]);
    assert (Hf2:derives C (fact (up 5 T) (Succ (up 5 W)) Shift [next q (up 5 k);up 5 b;Var 4]))
      by (eapply three_equal;[apply next_equal;exact Hcut|eapply binary_second;exact Hinput|apply eq_reflexivity|exact Hchild2]);
    assert (HE1:derives C (Eq (up 5 a') (Var 3)))
      by (eapply at_unique;[apply under;exact Hleft|apply under;exact Hfirst|exact Hf1]);
    assert (HE2:derives C (Eq (up 5 b') (Var 4)))
      by (eapply at_unique;[apply under;exact Hright|apply under;exact Hsecond|exact Hf2])
  end.
  eapply transitivity;[apply symmetry;exact Houtput|apply binary_equal;apply symmetry;assumption].
Defined.
End ArithmeticShiftBinaryValues.
Print Assumptions ArithmeticShiftBinaryValues.node_output.
