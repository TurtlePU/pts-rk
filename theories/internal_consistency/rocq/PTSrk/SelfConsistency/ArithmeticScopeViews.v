(** Original Scope inversion supplies the actual variable bound and the
    two annotated children. No native well-scoping judgment is substituted. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticTreeDeductions ArithmeticArgumentPruning
  ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments ArithmeticConstructorInversion
  ArithmeticNaturalFunctionality ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews.
Module ArithmeticScopeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticConstructorInversion.ArithmeticConstructorInversion ArithmeticNaturalFunctionality.ArithmeticNaturalFunctionality
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors
  ArithmeticScopeClauseViews.ArithmeticScopeClauseViews.
Definition variable_bound G W T n a i (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Scope [n;unary TVar a]))
  (HN:derives G (fact T (Succ W) Natural [a;i])) : derives G (Le (Succ i) n).
Proof.
  eapply run;[|exact (scope_invert G TVar W T (Succ W) n a HL HF)].
  change (branches [scope_variable] G W T (Succ W) (invoke Scope [n;unary TVar a]) (Le (Succ i) n)).
  split;[|exact tt];unfold branch.
  change (derives (matrix scope_variable T (Succ W) (invoke Scope [n;unary TVar a])::context 3 W G)
    (Le (Succ (up 3 i)) (up 3 n))).
  pose proof (push 3 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push 3 W G _ HN) as Hnum;unfold raise in Hnum;rewrite fact_rename in Hnum;cbn [map] in Hnum.
  match goal with |-derives ?C _ =>
    pose proof (argument C scope_variable T (Succ W) Scope [Var 0;unary TVar (Var 1)] [n;unary TVar a] 0 eq_refl (here _ _)) as Hlength;
    pose proof (argument C scope_variable T (Succ W) Scope [Var 0;unary TVar (Var 1)] [n;unary TVar a] 1 eq_refl (here _ _)) as Hinput;
    pose proof (leaf_natural C true T (Succ W) (invoke Scope [n;unary TVar a]) (here _ _)) as Hlocal;
    pose proof (leaf_guard C true T (Succ W) (invoke Scope [n;unary TVar a]) (here _ _)) as Hguard
  end.
  cbn [nth] in Hinput,Hlength;unfold up in Hinput;rewrite unary_rename in Hinput.
  match goal with |-derives ?C _ =>
    assert (Hactual:derives C (fact (up 3 T) (Succ (up 3 W)) Natural [up 3 a;Var 2])) by
      (eapply two_equal;[eapply unary_injective;exact Hinput|apply eq_reflexivity|exact Hlocal]);
    assert (Hequal:derives C (Eq (Var 2) (up 3 i))) by
      (eapply natural_unique;[apply under;exact HM|exact Hactual|apply under;exact Hnum])
  end.
  eapply right_equality;[exact Hlength|eapply left_equality;[apply successor;exact Hequal|exact Hguard]].
Defined.
Definition node_invert G q W T n a b (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Scope [n;binary (tag q) a b])) :
  derives G (program_at [node_clause q] W T (Succ W) (invoke Scope [n;binary (tag q) a b])).
Proof. pose proof (scope_invert G (tag q) W T (Succ W) n (ArithmeticTreeCodes.ArithmeticTreeCodes.pair_term a b) HL HF) as H;
  destruct q;exact H. Defined.
Definition node_children G q W T n a b (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Scope [n;binary (tag q) a b])) :
  derives G (And (fact T (Succ W) Scope [n;a]) (fact T (Succ W) Scope [next q n;b])).
Proof.
  eapply run;[|exact (node_invert G q W T n a b HL HF)].
  split;[|exact tt];unfold branch;rewrite node_size.
  unfold raise;cbn [rename_formula];rewrite !fact_rename;cbn [map];rewrite next_rename.
  match goal with |-derives ?C _ =>
    pose proof (argument C (node_clause q) T (Succ W) Scope [Var 0;binary (tag q) (Var 1) (Var 2)]
      [n;binary (tag q) a b] 0 (node_head q) (here _ _)) as Hlength;
    pose proof (argument C (node_clause q) T (Succ W) Scope [Var 0;binary (tag q) (Var 1) (Var 2)]
      [n;binary (tag q) a b] 1 (node_head q) (here _ _)) as Hinput;
    pose proof (first_scope C q T (Succ W) (invoke Scope [n;binary (tag q) a b]) (here _ _)) as HA;
    pose proof (second_scope C q T (Succ W) (invoke Scope [n;binary (tag q) a b]) (here _ _)) as HB
  end.
  rewrite node_size in Hlength,Hinput;cbn [nth] in Hlength,Hinput.
  unfold up in Hinput;rewrite binary_rename in Hinput.
  apply and_intro.
  - eapply two_equal;[exact Hlength|eapply binary_first;exact Hinput|exact HA].
  - eapply two_equal;[apply next_equal;exact Hlength|eapply binary_second;exact Hinput|exact HB].
Defined.
End ArithmeticScopeViews.
Print Assumptions ArithmeticScopeViews.variable_bound.
Print Assumptions ArithmeticScopeViews.node_children.
