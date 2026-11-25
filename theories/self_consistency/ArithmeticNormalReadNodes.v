(** Normal-input readback at all three binary constructors. Both child
    equalities use strict source-code descent, including annotations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases
  ArithmeticNormalViews ArithmeticNormalReadSyntax.
Module ArithmeticNormalReadNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticNormalReadSyntax.ArithmeticNormalReadSyntax.
Definition node_step G q V R m T k t d u (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property ReadIdentity V T (Succ V)) t))
  (HF:derives G (fact T (Succ V) (normal_op (normal q)) [k;t])) :
  branch (clause q) G V R m T (Succ V) (query (op (normal q)) [k;t;d;u]) (Eq t u).
Proof.
  pose proof (push 7 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 7 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 7 V G _ HF) as Hnormal;unfold raise in Hnormal;rewrite fact_rename in Hnormal;cbn [map] in Hnormal.
  unfold branch;rewrite local_size;unfold raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;t;d;u] 0 (head_exact q) (here _ _)) as Hscope;
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;t;d;u] 1 (head_exact q) (here _ _)) as HI;
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;t;d;u] 3 (head_exact q) (here _ _)) as HO;
    pose proof (first_premise C q R m T (Succ V) (query (op (normal q)) [k;t;d;u]) (here _ _)) as HA;
    pose proof (second_premise C q R m T (Succ V) (query (op (normal q)) [k;t;d;u]) (here _ _)) as HB
  end.
  cbn [arguments nth] in Hscope,HI,HO;rewrite local_size in Hscope,HI,HO.
  match goal with |-derives ?C _=>assert (HN:derives C (fact (up 7 T) (Succ (up 7 V))
    (normal_op (normal q)) [Var 0;binary (tag q) (Var 1) (Var 2)])) by
    (eapply transport;[|apply under;exact Hnormal];
      split;[apply symmetry;exact Hscope|split;[apply symmetry;exact HI|exact tt]]);
    pose proof (ArithmeticNormalViews.node_children C q (up 7 V) (up 7 R) (up 7 m) (up 7 T)
      (Succ (up 7 V)) (Var 0) (Var 1) (Var 2) (under _ _ _ Hmodel) HN) as HC;
    assert (HEA:derives C (Eq (Var 1) (Var 5)));[|assert (HEB:derives C (Eq (Var 2) (Var 6)))] end.
  - eapply (use_at _ ReadIdentity (first_normal q)).
    + eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply first_bound]].
    + exact (and_left _ _ _ HC).
    + exact HA.
  - eapply (use_at _ ReadIdentity true).
    + eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply second_bound]].
    + exact (and_right _ _ _ HC).
    + exact HB.
  - eapply transitivity;[apply symmetry;exact HI|].
    eapply transitivity;[apply binary_equal;[exact HEA|exact HEB]|exact HO].
Defined.
End ArithmeticNormalReadNodes.
Print Assumptions ArithmeticNormalReadNodes.node_step.
