(** Sort/variable readbacks construct literal atomic normal forms, reusing
    the original Scope guard and an explicit bound on the new query. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticReadbackLeafSteps ArithmeticNormalConstructors ArithmeticNormalCarrier.
Module ArithmeticReadbackNormalityLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackLeafSteps.ArithmeticReadbackLeafSteps ArithmeticNormalConstructors.ArithmeticNormalConstructors
  ArithmeticNormalCarrier.ArithmeticNormalCarrier.
Definition leaf_step G variable V W R m T U k t d v (HM:derives G (model W R m U (Succ W)))
  (HB:derives G (Le (query AtomicNormal [k;v]) W)) :
  branch (clause variable) G V R m T (Succ V) (query ReadA [k;t;d;v])
    (fact U (Succ W) AtomicNormal [k;v]).
Proof.
  pose proof (push 2 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 2 V G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;
    unfold query in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  unfold branch;rewrite local_size;unfold raise;rewrite fact_rename;cbn [map].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause variable) R m T (Succ V) (slot ReadA) (arguments variable)
      [k;t;d;v] 0 (head_exact variable) (here _ _)) as Hscope;
    pose proof (argument C (clause variable) R m T (Succ V) (slot ReadA) (arguments variable)
      [k;t;d;v] 3 (head_exact variable) (here _ _)) as HO;
    assert (HS:derives C (ArithmeticCheckerFacts.fact (up 2 R) (up 2 m) Scope [Var 0;unary (tag variable) (Var 1)]))
  end.
  { match goal with |-derives ?C _=>
      pose proof (external_premise C (clause variable) R m T (Succ V) (query ReadA [k;t;d;v])
        0 Scope [Var 0;unary (tag variable) (Var 1)] ltac:(destruct variable;cbn;lia)
        ltac:(destruct variable;reflexivity) (here _ _)) as HS end.
    rewrite local_size in HS;exact HS. }
  cbn [arguments nth] in Hscope,HO;rewrite local_size in Hscope,HO.
  eapply (transport _ _ _ _ [Var 0;unary (tag variable) (Var 1)]);
    [split;[exact Hscope|split;[exact HO|exact tt]]|].
  eapply (leaf _ variable);[apply under;exact Hmodel|exact HS|].
  eapply (equal_bound _ false);[exact Hscope|exact HO|apply under;exact Hbound].
Defined.
End ArithmeticReadbackNormalityLeaves.
Print Assumptions ArithmeticReadbackNormalityLeaves.leaf_step.
