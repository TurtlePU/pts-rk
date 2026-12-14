(** All three recursive Shift clauses use one smaller-code argument. In
    particular the binder's successor cutoff is covered by the quantified
    property; its carrier bound is recovered from the actual child fact. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticCheckerProgram
  ArithmeticCallArguments ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticBinaryConstructors ArithmeticShiftFunctionSyntax ArithmeticShiftBinaryValues.
Module ArithmeticShiftBinarySteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallArguments.ArithmeticCallArguments
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticShiftFunctionSyntax.ArithmeticShiftFunctionSyntax ArithmeticShiftBinaryValues.ArithmeticShiftBinaryValues.
Definition node_step G q W T k x u v (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T (Succ W)) x))
  (HK:derives G (fact T (Succ W) Shift [k;x;v])) :
  branch (clause q) G W T (Succ W) (invoke Shift [k;x;u]) (Eq u v).
Proof.
  unfold branch;rewrite local_size.
  change (derives (matrix (clause q) T (Succ W) (invoke Shift [k;x;u])::context 5 W G)
    (Eq (up 5 u) (up 5 v))).
  pose proof (push 5 W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 5 W G _ HK) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  match goal with |-derives ?C _ =>
    pose proof (argument C (clause q) T (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)]
      [k;x;u] 0 (head_exact q) (here _ _)) as Hcut;
    pose proof (argument C (clause q) T (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)]
      [k;x;u] 1 (head_exact q) (here _ _)) as Hinput;
    pose proof (argument C (clause q) T (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)]
      [k;x;u] 2 (head_exact q) (here _ _)) as Houtput;
    pose proof (first_premise C q T (Succ W) (invoke Shift [k;x;u]) (here _ _)) as Hchild1;
    pose proof (second_premise C q T (Succ W) (invoke Shift [k;x;u]) (here _ _)) as Hchild2
  end.
  rewrite local_size in Hcut,Hinput,Houtput;cbn [nth] in Hcut,Hinput,Houtput.
  match goal with |-derives ?C _ =>
    assert (HB1:derives C (Le (Succ (Var 1)) (up 5 x)))
      by (eapply right_equality;[exact Hinput|apply first_bound]);
    assert (HB2:derives C (Le (Succ (Var 2)) (up 5 x)))
      by (eapply right_equality;[exact Hinput|apply second_bound]);
    assert (HU1:derives C (at_code (up 5 W) (up 5 T) (Succ (up 5 W)) (Var 1)))
      by (eapply prior_value;[apply under;exact Hprior|exact HB1]);
    assert (HU2:derives C (at_code (up 5 W) (up 5 T) (Succ (up 5 W)) (Var 2)))
      by (eapply prior_value;[apply under;exact Hprior|exact HB2]);
    assert (Hother:derives C (fact (up 5 T) (Succ (up 5 W)) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);up 5 v]))
      by (eapply three_equal;[apply symmetry;exact Hcut|apply symmetry;exact Hinput|apply eq_reflexivity|apply under;exact Hfact]);
    assert (HE:derives C (Eq (up 5 v) (binary (tag q) (Var 3) (Var 4))))
      by (eapply node_output;[apply under;exact Hmodel|exact HU1|exact HU2|exact Hchild1|exact Hchild2|exact Hother])
  end.
  eapply transitivity;[apply symmetry;exact Houtput|apply symmetry;exact HE].
Defined.
End ArithmeticShiftBinarySteps.
Print Assumptions ArithmeticShiftBinarySteps.node_step.
