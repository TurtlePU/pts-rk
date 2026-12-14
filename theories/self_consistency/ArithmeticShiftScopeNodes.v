(** Shared Pi/Lam/App step for actual EA Shift scope preservation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticCallSyntax
  ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors
  ArithmeticScopeConstructors ArithmeticScopeViews ArithmeticStructuralCallBounds ArithmeticScopeWeakeningSteps ArithmeticShiftScopeSyntax.
Module ArithmeticShiftScopeNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors
  ArithmeticScopeViews.ArithmeticScopeViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticScopeWeakeningSteps.ArithmeticScopeWeakeningSteps ArithmeticShiftScopeSyntax.ArithmeticShiftScopeSyntax.
Lemma next_succ q n : next q (Succ n)=Succ (next q n).
Proof. destruct q;reflexivity. Qed.
Definition node_step G q W T n k t u (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T) t)) (HS:derives G (fact T (Succ W) Scope [n;t]))
  (HB:derives G (Le (invoke Scope [Succ n;u]) W)) :
  branch (clause q) G W T (Succ W) (invoke Shift [k;t;u]) (fact T (Succ W) Scope [Succ n;u]).
Proof.
  unfold branch;rewrite local_size.
  change (derives (matrix (clause q) T (Succ W) (invoke Shift [k;t;u])::context 5 W G)
    (raise 5 (fact T (Succ W) Scope [Succ n;u]))).
  unfold raise;rewrite fact_rename;cbn [map].
  pose proof (push 5 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push 5 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 5 W G _ HS) as Hscope;unfold raise in Hscope;rewrite fact_rename in Hscope;cbn [map] in Hscope.
  pose proof (push 5 W G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  match goal with |-derives ?C _ =>
    pose proof (argument C (clause q) T (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 1 (head_exact q) (here _ _)) as Hinput;
    pose proof (argument C (clause q) T (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 2 (head_exact q) (here _ _)) as Houtput;
    pose proof (first_premise C q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as Hfirst;
    pose proof (second_premise C q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as Hsecond
  end.
  rewrite local_size in Hinput,Houtput;cbn [nth] in Hinput,Houtput.
  match goal with |-derives ?C _ =>
    assert (Hnode:derives C (fact (up 5 T) (Succ (up 5 W)) Scope [up 5 n;binary (tag q) (Var 1) (Var 2)])) by
      (eapply two_equal;[apply eq_reflexivity|apply symmetry;exact Hinput|apply under;exact Hscope]);
    pose proof (node_children C q (up 5 W) (up 5 T) (up 5 n) (Var 1) (Var 2) (under _ _ _ HM) Hnode) as Hchildren;
    assert (Hroot:derives C (Le (invoke Scope [Succ (up 5 n);binary (tag q) (Var 3) (Var 4)]) (up 5 W))) by
      (eapply query_bound;[exact Houtput|apply under;exact Hbound]);
    assert (HU1:derives C (at_code (up 5 W) (up 5 T) (Var 1))) by
      (eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact Hinput|apply first_bound]]);
    assert (HU2:derives C (at_code (up 5 W) (up 5 T) (Var 2))) by
      (eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact Hinput|apply second_bound]])
  end.
  eapply two_equal;[apply eq_reflexivity|exact Houtput|].
  eapply node;[apply under;exact HM| | |exact Hroot].
  - eapply use_at;[exact HU1|eapply and_left;exact Hchildren|exact Hfirst|].
    eapply transitive;[apply first_call|exact Hroot].
  - match goal with |-derives ?C _ =>change (derives C (fact (up 5 T) (Succ (up 5 W)) Scope [next q (Succ (up 5 n));Var 4])) end.
    rewrite next_succ.
    eapply use_at;[exact HU2|eapply and_right;exact Hchildren|exact Hsecond|].
    rewrite <-next_succ;eapply transitive;[apply second_call|exact Hroot].
Defined.
End ArithmeticShiftScopeNodes.
Print Assumptions ArithmeticShiftScopeNodes.node_step.
