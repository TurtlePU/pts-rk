(** Readback's binary clauses construct the corresponding normal-form
    facts. Both recursive uses descend in the first certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases
  ArithmeticReadbackImageSyntax ArithmeticNormalConstructors ArithmeticNormalCarrier.
Module ArithmeticReadbackNormalityNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticNormalConstructors.ArithmeticNormalConstructors ArithmeticNormalCarrier.ArithmeticNormalCarrier.
Definition node_step G q V W R m T U k t d v (HM:derives G (model W R m U (Succ W)))
  (HP:derives G (before (property V W T U) d))
  (HB:derives G (Le (query (normal_op (normal q)) [k;v]) W)) :
  branch (clause q) G V R m T (Succ V) (query (op (normal q)) [k;t;d;v])
    (fact U (Succ W) (normal_op (normal q)) [k;v]).
Proof.
  pose proof (push 7 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 7 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 7 V G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;
    unfold query in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  unfold branch;rewrite local_size;unfold raise;rewrite fact_rename;cbn [map].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;t;d;v] 0 (head_exact q) (here _ _)) as Hscope;
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;t;d;v] 2 (head_exact q) (here _ _)) as HC;
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;t;d;v] 3 (head_exact q) (here _ _)) as HO;
    pose proof (first_premise C q R m T (Succ V) (query (op (normal q)) [k;t;d;v]) (here _ _)) as HS1;
    pose proof (second_premise C q R m T (Succ V) (query (op (normal q)) [k;t;d;v]) (here _ _)) as HS2
  end.
  cbn [arguments nth] in Hscope,HC,HO;rewrite local_size in Hscope,HC,HO.
  eapply (transport _ _ _ _ [Var 0;binary (tag q) (Var 5) (Var 6)]);
    [split;[exact Hscope|split;[exact HO|exact tt]]|].
  eapply (node _ q);[apply under;exact Hmodel| | |].
  - eapply (use_one _ (first_normal q));[eapply prior_one;
      [apply under;exact Hprior|eapply right_equality;[exact HC|apply first_bound]]|exact HS1].
  - eapply (use_one _ true);[eapply prior_one;
      [apply under;exact Hprior|eapply right_equality;[exact HC|apply second_bound]]|exact HS2].
  - eapply equal_bound;[exact Hscope|exact HO|apply under;exact Hbound].
Defined.
End ArithmeticReadbackNormalityNodes.
Print Assumptions ArithmeticReadbackNormalityNodes.node_step.
