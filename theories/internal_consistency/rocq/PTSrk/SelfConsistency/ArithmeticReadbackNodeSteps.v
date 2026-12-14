(** Discharge both child-uniqueness premises from strict descent in the first
    literal readback certificate. One deduction covers all binary clauses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackNodeView.
Module ArithmeticReadbackNodeSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
  ArithmeticReadbackNodeView.ArithmeticReadbackNodeView.
Definition node_step G q V R m T k t d e u v (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property V T (Succ V)) d))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (op (normal q)) [k;t;e;v])) :
  branch (clause q) G V R m T (Succ V) (query (op (normal q)) [k;t;d;u]) (Eq u v).
Proof.
  pose proof (push 7 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 7 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 7 V G _ HK) as Hother;unfold raise in Hother;rewrite fact_rename in Hother;cbn [map] in Hother.
  unfold branch;rewrite local_size;unfold raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;t;d;u] 0 (head_exact q) (here _ _)) as Hscope;
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;t;d;u] 1 (head_exact q) (here _ _)) as HI;
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;t;d;u] 2 (head_exact q) (here _ _)) as HC;
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;t;d;u] 3 (head_exact q) (here _ _)) as HO;
    pose proof (first_premise C q R m T (Succ V) (query (op (normal q)) [k;t;d;u]) (here _ _)) as HS1;
    pose proof (second_premise C q R m T (Succ V) (query (op (normal q)) [k;t;d;u]) (here _ _)) as HS2
  end.
  cbn [arguments nth] in Hscope,HI,HC,HO;rewrite local_size in Hscope,HI,HC,HO.
  eapply transitivity;[apply symmetry;exact HO|].
  eapply (node_value _ q);[apply under;exact Hmodel| | |exact HS1|exact HS2|].
  - eapply prior_one;[apply under;exact Hprior|eapply right_equality;[exact HC|apply first_bound]].
  - eapply prior_one;[apply under;exact Hprior|eapply right_equality;[exact HC|apply second_bound]].
  - eapply transport;[|apply under;exact Hother].
    split;[apply symmetry;exact Hscope|split;[apply symmetry;exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticReadbackNodeSteps.
Print Assumptions ArithmeticReadbackNodeSteps.node_step.
