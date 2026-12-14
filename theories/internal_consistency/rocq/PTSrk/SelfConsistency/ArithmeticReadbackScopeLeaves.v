(** Both scopes of the literal sort/variable readback come from its
    original Scope premise. No new numeric guard is substituted for it. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticModelCarrier
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeConstructors ArithmeticStructuralCallBounds ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackLeafSteps.
Module ArithmeticReadbackScopeLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax
  ArithmeticReadbackScopeBounds.ArithmeticReadbackScopeBounds.
Import ArithmeticReadbackLeafSteps.ArithmeticReadbackLeafSteps.
Definition leaf_step G variable out V B W R T U k t d v
  (HC:derives G (Le B W)) (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W))) :
  branch (clause variable) G V R (Succ B) T (Succ V) (query ReadA [k;t;d;v])
    (fact U (Succ W) Scope [k;endpoint out t v]).
Proof.
  pose proof (push 2 V G _ HC) as PC.
  pose proof (push 2 V G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 2 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
  unfold branch;rewrite local_size;unfold raise;rewrite fact_rename;cbn [map];rewrite endpoint_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause variable) R (Succ B) T (Succ V) (slot ReadA) (arguments variable)
      [k;t;d;v] 0 (head_exact variable) (here _ _)) as Hscope;
    pose proof (argument C (clause variable) R (Succ B) T (Succ V) (slot ReadA) (arguments variable)
      [k;t;d;v] 1 (head_exact variable) (here _ _)) as HI;
    pose proof (argument C (clause variable) R (Succ B) T (Succ V) (slot ReadA) (arguments variable)
      [k;t;d;v] 3 (head_exact variable) (here _ _)) as HO;
    pose proof (external_premise C (clause variable) R (Succ B) T (Succ V) (query ReadA [k;t;d;v])
      0 Scope [Var 0;unary (tag variable) (Var 1)] ltac:(destruct variable;cbn;lia)
      ltac:(destruct variable;reflexivity) (here _ _)) as HS
  end.
  cbn [arguments nth] in Hscope,HI,HO;rewrite local_size in Hscope,HI,HO,HS.
  eapply two_equal;[exact Hscope| |].
  - destruct out;[exact HO|exact HI].
  - eapply ArithmeticModelCarrier.original_fact;[apply under;exact PC|apply under;exact PR|apply under;exact PU|exact HS].
Defined.
End ArithmeticReadbackScopeLeaves.
Print Assumptions ArithmeticReadbackScopeLeaves.leaf_step.
