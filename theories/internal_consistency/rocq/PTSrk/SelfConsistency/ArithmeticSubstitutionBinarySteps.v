(** Smaller-code induction steps for all three original recursive substitution
    clauses. Both cutoff and replacement parameters are quantified in the
    induction property; their bounds come from actual premise facts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticCheckerProgram
  ArithmeticCallArguments ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors
  ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionFunctionSyntax ArithmeticSubstitutionBinaryValues.
Module ArithmeticSubstitutionBinarySteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallArguments.ArithmeticCallArguments
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors
  ArithmeticSubstitutionFunctionSyntax.ArithmeticSubstitutionFunctionSyntax ArithmeticSubstitutionBinaryValues.ArithmeticSubstitutionBinaryValues.
Definition node_step G q W T k w x u v (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T (Succ W)) x))
  (HK:derives G (fact T (Succ W) Substitute [k;w;x;v])) :
  branch (clause q) G W T (Succ W) (invoke Substitute [k;w;x;u]) (Eq u v).
Proof.
  unfold branch.
  set (m:=local_count (clause q)) in *.
  change (derives (matrix (clause q) T (Succ W) (invoke Substitute [k;w;x;u])::context m W G)
    (Eq (up m u) (up m v))).
  pose proof (push m W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push m W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push m W G _ HK) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  match goal with |-derives ?C _ =>
    pose proof (argument C (clause q) T (Succ W) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
      [k;w;x;u] 0 (head_exact q) (here _ _)) as Hcut;
    pose proof (argument C (clause q) T (Succ W) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
      [k;w;x;u] 1 (head_exact q) (here _ _)) as Hreplacement;
    pose proof (argument C (clause q) T (Succ W) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
      [k;w;x;u] 2 (head_exact q) (here _ _)) as Hinput;
    pose proof (argument C (clause q) T (Succ W) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
      [k;w;x;u] 3 (head_exact q) (here _ _)) as Houtput;
    pose proof (link_premise C q T (Succ W) (invoke Substitute [k;w;x;u]) (here _ _)) as Hlink;
    pose proof (first_premise C q T (Succ W) (invoke Substitute [k;w;x;u]) (here _ _)) as Hchild1;
    pose proof (second_premise C q T (Succ W) (invoke Substitute [k;w;x;u]) (here _ _)) as Hchild2
  end.
  cbn [nth] in Hcut,Hreplacement,Hinput,Houtput.
  match goal with |-derives ?C _ =>
    assert (HB1:derives C (Le (Succ (Var 2)) (up m x)))
      by (eapply right_equality;[exact Hinput|apply first_bound]);
    assert (HB2:derives C (Le (Succ (Var 3)) (up m x)))
      by (eapply right_equality;[exact Hinput|apply second_bound]);
    assert (HU1:derives C (at_code (up m W) (up m T) (Succ (up m W)) (Var 2)))
      by (eapply prior_value;[apply under;exact Hprior|exact HB1]);
    assert (HU2:derives C (at_code (up m W) (up m T) (Succ (up m W)) (Var 3)))
      by (eapply prior_value;[apply under;exact Hprior|exact HB2]);
    assert (Hother:derives C (fact (up m T) (Succ (up m W)) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);up m v]))
      by (eapply four_equal;[apply symmetry;exact Hcut|apply symmetry;exact Hreplacement|
        apply symmetry;exact Hinput|apply eq_reflexivity|apply under;exact Hfact]);
    assert (HE:derives C (Eq (up m v) (binary (tag q) (Var 4) (Var 5))))
      by (eapply (node_output _ q);[apply under;exact Hmodel|exact HU1|exact HU2|exact Hlink|exact Hchild1|exact Hchild2|exact Hother])
  end.
  eapply transitivity;[apply symmetry;exact Houtput|apply symmetry;exact HE].
Defined.
End ArithmeticSubstitutionBinarySteps.
Print Assumptions ArithmeticSubstitutionBinarySteps.node_step.
