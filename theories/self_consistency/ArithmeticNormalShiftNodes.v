(** Binary normal forms are preserved by original Shift. Both recursive
    head bounds follow from the new parent; binder scopes use next_succ. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticCallSyntax ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticClauseArguments ArithmeticFactTransport ArithmeticStructuralCallBounds ArithmeticShiftScopeNodes ArithmeticScopeWeakeningSteps
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases
  ArithmeticNormalConstructors ArithmeticNormalViews ArithmeticNormalCallBounds ArithmeticNormalShiftSyntax ArithmeticBinaryConstructors.
Module ArithmeticNormalShiftNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
  ArithmeticNormalViews.ArithmeticNormalViews ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
  ArithmeticNormalShiftSyntax.ArithmeticNormalShiftSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition node_step G q V W R T n k t u (HM:derives G (model V R (Succ W) T (Succ V)))
  (HP:derives G (before (property V W R T) t))
  (HN:derives G (fact T (Succ V) (normal_op (normal q)) [n;t]))
  (HB:derives G (Le (invoke Scope [Succ n;u]) W)) (HC:derives G (Le (both_head (Succ n) u) V)) :
  branch (clause q) G W R (Succ W) (invoke Shift [k;t;u])
    (fact T (Succ V) (normal_op (normal q)) [Succ n;u]).
Proof.
  pose proof (push 5 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 5 W G _ HN) as Hnormal;unfold raise in Hnormal;rewrite fact_rename in Hnormal;cbn [map] in Hnormal.
  pose proof (push 5 W G _ HB) as Hscopebound;unfold raise in Hscopebound;cbn [rename_formula] in Hscopebound;rewrite invoke_rename in Hscopebound;cbn [map rename_term] in Hscopebound.
  pose proof (push 5 W G _ HC) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite both_rename in Hbound.
  unfold branch;rewrite local_size;unfold raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx (clause q) R (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 1 (head_exact q) (here _ _)) as HI;
    pose proof (argument Ctx (clause q) R (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 2 (head_exact q) (here _ _)) as HO;
    pose proof (first_premise Ctx q R (Succ W) (invoke Shift [k;t;u]) (here _ _)) as HS1;
    pose proof (second_premise Ctx q R (Succ W) (invoke Shift [k;t;u]) (here _ _)) as HS2
  end.
  rewrite local_size in HI,HO;cbn [nth] in HI,HO.
  match goal with |-derives ?Ctx _=>
    assert (Hnode:derives Ctx (fact (up 5 T) (Succ (up 5 V)) (normal_op (normal q))
      [up 5 n;binary (tag q) (Var 1) (Var 2)]))
      by (eapply transport;[|apply under;exact Hnormal];
        split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]]);
    pose proof (node_children Ctx q (up 5 V) (up 5 R) (Succ (up 5 W)) (up 5 T) (Succ (up 5 V))
      (up 5 n) (Var 1) (Var 2) (under _ _ _ Hmodel) Hnode) as Hchildren;
    assert (Hscope:derives Ctx (Le (invoke Scope [Succ (up 5 n);binary (tag q) (Var 3) (Var 4)]) (up 5 W)))
      by (eapply ArithmeticScopeWeakeningSteps.query_bound;[exact HO|apply under;exact Hscopebound]);
    assert (Hroot:derives Ctx (Le (both_head (Succ (up 5 n)) (binary (tag q) (Var 3) (Var 4))) (up 5 V)))
      by (eapply equal_bound;[exact HO|apply under;exact Hbound]);
    assert (HU1:derives Ctx (at_code (first_normal q) (up 5 V) (up 5 W) (up 5 R) (up 5 T) (Var 1)))
      by (eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply first_bound]]);
    assert (HU2:derives Ctx (at_code true (up 5 V) (up 5 W) (up 5 R) (up 5 T) (Var 2)))
      by (eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply second_bound]])
  end.
  eapply (transport _ _ _ _ [Succ (up 5 n);binary (tag q) (Var 3) (Var 4)]);
    [split;[apply eq_reflexivity|split;[exact HO|exact tt]]|].
  eapply (ArithmeticNormalConstructors.node _ q);[apply under;exact Hmodel| | |].
  - eapply (use_at _ (first_normal q));[exact HU1|eapply and_left;exact Hchildren|exact HS1| |].
    + eapply transitive;[apply first_call|exact Hscope].
    + eapply transitive;[apply first_head|exact Hroot].
  - match goal with |-derives ?Ctx _=>change (derives Ctx
      (fact (up 5 T) (Succ (up 5 V)) Normal [next q (Succ (up 5 n));Var 4])) end.
    rewrite ArithmeticShiftScopeNodes.next_succ.
    eapply (use_at _ true);[exact HU2|eapply and_right;exact Hchildren|exact HS2| |].
    + rewrite <-ArithmeticShiftScopeNodes.next_succ;eapply transitive;[apply second_call|exact Hscope].
    + rewrite <-ArithmeticShiftScopeNodes.next_succ;eapply transitive;[apply second_head|exact Hroot].
  - eapply transitive;[apply kind_bound|exact Hroot].
Defined.
End ArithmeticNormalShiftNodes.
Print Assumptions ArithmeticNormalShiftNodes.node_step.
