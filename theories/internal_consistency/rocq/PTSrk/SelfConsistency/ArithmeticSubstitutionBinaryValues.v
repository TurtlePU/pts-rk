(** Recursive substitution outputs agree once their smaller input operations
    agree. The binder's two shifted replacements are compared by the already
    proved full Shift functionality, not by a new semantic hypothesis. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCallArguments ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors
  ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionFunctionSyntax.
Module ArithmeticSubstitutionBinaryValues.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallArguments.ArithmeticCallArguments
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors
  ArithmeticSubstitutionFunctionSyntax.ArithmeticSubstitutionFunctionSyntax.
Definition node_output G q W T k v w a b a' b' u (HL:derives G (model W T (Succ W)))
  (HA:derives G (at_code W T (Succ W) a)) (HB:derives G (at_code W T (Succ W) b))
  (HW:derives G (link q T (Succ W) v w))
  (HF:derives G (fact T (Succ W) Substitute [k;v;a;a']))
  (HK:derives G (fact T (Succ W) Substitute [next q k;w;b;b']))
  (HU:derives G (fact T (Succ W) Substitute [k;v;binary (tag q) a b;u])) :
  derives G (Eq u (binary (tag q) a' b')).
Proof.
  eapply run;[|exact (invert G q W T (Succ W) k v a b u HL HU)].
  split;[|exact tt].
  unfold branch,raise;cbn [rename_formula];rewrite binary_rename.
  set (m:=local_count (clause q)) in *.
  pose proof (push m W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push m W G _ HA) as Hleft;unfold raise in Hleft;rewrite at_rename in Hleft.
  pose proof (push m W G _ HB) as Hright;unfold raise in Hright;rewrite at_rename in Hright.
  pose proof (push m W G _ HW) as Hlift;unfold raise in Hlift;rewrite link_rename in Hlift.
  pose proof (push m W G _ HF) as Hfirst;unfold raise in Hfirst;rewrite fact_rename in Hfirst;cbn [map] in Hfirst.
  pose proof (push m W G _ HK) as Hsecond;unfold raise in Hsecond;rewrite fact_rename in Hsecond;cbn [map] in Hsecond.
  rewrite next_rename in Hsecond.
  match goal with |-derives ?C _ =>
    pose proof (argument C (clause q) T (Succ W) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
      [k;v;binary (tag q) a b;u] 0 (head_exact q) (here _ _)) as Hcut;
    pose proof (argument C (clause q) T (Succ W) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
      [k;v;binary (tag q) a b;u] 1 (head_exact q) (here _ _)) as Hreplacement;
    pose proof (argument C (clause q) T (Succ W) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
      [k;v;binary (tag q) a b;u] 2 (head_exact q) (here _ _)) as Hinput;
    pose proof (argument C (clause q) T (Succ W) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
      [k;v;binary (tag q) a b;u] 3 (head_exact q) (here _ _)) as Houtput;
    pose proof (link_premise C q T (Succ W) (invoke Substitute [k;v;binary (tag q) a b;u]) (here _ _)) as Hchildlink;
    pose proof (first_premise C q T (Succ W) (invoke Substitute [k;v;binary (tag q) a b;u]) (here _ _)) as Hchild1;
    pose proof (second_premise C q T (Succ W) (invoke Substitute [k;v;binary (tag q) a b;u]) (here _ _)) as Hchild2
  end.
  cbn [nth] in Hcut,Hreplacement,Hinput,Houtput.
  unfold up in Hinput;rewrite binary_rename in Hinput.
  match goal with |-derives ?C _ =>
    assert (HLactual:derives C (link q (up m T) (Succ (up m W)) (up m v) (replacement q)))
      by (eapply link_equal;[exact Hreplacement|apply eq_reflexivity|exact Hchildlink]);
    assert (HLagree:derives C (Eq (up m w) (replacement q)))
      by (eapply link_unique;[apply under;exact Hmodel|apply under;exact Hlift|exact HLactual]);
    assert (Hf1:derives C (fact (up m T) (Succ (up m W)) Substitute [up m k;up m v;up m a;Var 4]))
      by (eapply four_equal;[exact Hcut|exact Hreplacement|eapply binary_first;exact Hinput|apply eq_reflexivity|exact Hchild1]);
    assert (Hf2:derives C (fact (up m T) (Succ (up m W)) Substitute [next q (up m k);up m w;up m b;Var 5]))
      by (eapply four_equal;[apply next_equal;exact Hcut|apply symmetry;exact HLagree|eapply binary_second;exact Hinput|apply eq_reflexivity|exact Hchild2]);
    assert (HE1:derives C (Eq (up m a') (Var 4)))
      by (eapply at_unique;[apply under;exact Hleft|apply under;exact Hfirst|exact Hf1]);
    assert (HE2:derives C (Eq (up m b') (Var 5)))
      by (eapply at_unique;[apply under;exact Hright|apply under;exact Hsecond|exact Hf2])
  end.
  eapply transitivity;[apply symmetry;exact Houtput|apply binary_equal;apply symmetry;assumption].
Defined.
End ArithmeticSubstitutionBinaryValues.
Print Assumptions ArithmeticSubstitutionBinaryValues.node_output.
