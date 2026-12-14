(** The five literal Scope clauses preserve enlargement of the context length.
    All newly constructed child heads are bounded by the original target head. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticCheckerProgram
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors
  ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticScopeWeakeningSyntax.
Module ArithmeticScopeWeakeningSteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallCongruence.ArithmeticCallCongruence
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors
  ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticScopeWeakeningSyntax.ArithmeticScopeWeakeningSyntax.
Definition query_bound G W m a t (E:derives G (Eq a t))
  (HB:derives G (Le (invoke Scope [m;t]) W)) : derives G (Le (invoke Scope [m;a]) W).
Proof. eapply left_equality;[apply symmetry;apply call_two_equal;[apply eq_reflexivity|exact E]|exact HB]. Defined.
Definition leaf_step G variable W T n m t (HL:derives G (model W T (Succ W)))
  (HN:derives G (Le n m)) (HB:derives G (Le (invoke Scope [m;t]) W)) :
  branch (leaf_clause variable) G W T (Succ W) (invoke Scope [n;t]) (fact T (Succ W) Scope [m;t]).
Proof.
  unfold branch;rewrite leaf_size.
  change (derives (matrix (leaf_clause variable) T (Succ W) (invoke Scope [n;t])::context 3 W G)
    (raise 3 (fact T (Succ W) Scope [m;t]))).
  unfold raise;rewrite fact_rename;cbn [map].
  pose proof (push 3 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push 3 W G _ HN) as Hlength;unfold raise in Hlength;cbn [rename_formula] in Hlength.
  pose proof (push 3 W G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  match goal with |-derives ?C _ =>
    pose proof (argument C (leaf_clause variable) T (Succ W) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [n;t] 0 (leaf_head variable) (here _ _)) as Hn;
    pose proof (argument C (leaf_clause variable) T (Succ W) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [n;t] 1 (leaf_head variable) (here _ _)) as Ht;
    pose proof (leaf_natural C variable T (Succ W) (invoke Scope [n;t]) (here _ _)) as HF;
    pose proof (leaf_guard C variable T (Succ W) (invoke Scope [n;t]) (here _ _)) as HG
  end.
  rewrite leaf_size in Hn,Ht;cbn [nth] in Hn,Ht.
  eapply two_equal;[apply eq_reflexivity|exact Ht|].
  eapply leaf;[apply under;exact HM|exact HF| |eapply query_bound;[exact Ht|apply under;exact Hbound]].
  destruct variable;[|apply eq_reflexivity].
  eapply transitive;[eapply right_equality;[exact Hn|exact HG]|apply under;exact Hlength].
Defined.
Definition next_monotone G q n m (H:derives G (Le n m)) : derives G (Le (next q n) (next q m)).
Proof. destruct q;try apply successor_monotone;exact H. Defined.
Definition node_step G q W T n m t (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T) t)) (HN:derives G (Le n m))
  (HB:derives G (Le (invoke Scope [m;t]) W)) :
  branch (node_clause q) G W T (Succ W) (invoke Scope [n;t]) (fact T (Succ W) Scope [m;t]).
Proof.
  unfold branch;rewrite node_size.
  change (derives (matrix (node_clause q) T (Succ W) (invoke Scope [n;t])::context 3 W G)
    (raise 3 (fact T (Succ W) Scope [m;t]))).
  unfold raise;rewrite fact_rename;cbn [map].
  pose proof (push 3 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push 3 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 3 W G _ HN) as Hlength;unfold raise in Hlength;cbn [rename_formula] in Hlength.
  pose proof (push 3 W G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  match goal with |-derives ?C _ =>
    pose proof (argument C (node_clause q) T (Succ W) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 0 (node_head q) (here _ _)) as Hn;
    pose proof (argument C (node_clause q) T (Succ W) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 1 (node_head q) (here _ _)) as Ht;
    pose proof (first_scope C q T (Succ W) (invoke Scope [n;t]) (here _ _)) as HA;
    pose proof (second_scope C q T (Succ W) (invoke Scope [n;t]) (here _ _)) as HC
  end.
  rewrite node_size in Hn,Ht;cbn [nth] in Hn,Ht.
  match goal with |-derives ?C _ =>
    assert (Hlen:derives C (Le (Var 0) (up 3 m))) by
      (eapply left_equality;[apply symmetry;exact Hn|apply under;exact Hlength]);
    assert (Hroot:derives C (Le (invoke Scope [up 3 m;binary (tag q) (Var 1) (Var 2)]) (up 3 W))) by
      (eapply query_bound;[exact Ht|apply under;exact Hbound]);
    assert (HU1:derives C (stable (up 3 W) (up 3 T) (Var 1))) by
      (eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact Ht|apply first_bound]]);
    assert (HU2:derives C (stable (up 3 W) (up 3 T) (Var 2))) by
      (eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact Ht|apply second_bound]])
  end.
  eapply two_equal;[apply eq_reflexivity|exact Ht|].
  eapply node;[apply under;exact HM| | |exact Hroot].
  - eapply use_stable;[exact HU1|exact Hlen|exact HA|].
    eapply transitive;[apply first_call|exact Hroot].
  - eapply use_stable;[exact HU2|apply next_monotone;exact Hlen|exact HC|].
    eapply transitive;[apply second_call|exact Hroot].
Defined.
End ArithmeticScopeWeakeningSteps.
Print Assumptions ArithmeticScopeWeakeningSteps.leaf_step.
Print Assumptions ArithmeticScopeWeakeningSteps.node_step.
