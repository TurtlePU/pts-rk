(** Literal Scope branch metadata and guarded projections, shared by the
    weakening and operation-preservation deductions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticClauseInvariant ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticClauseArguments
  ArithmeticBinaryConstructors ArithmeticScopeConstructors.
Module ArithmeticScopeClauseViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors.
Lemma leaf_size variable : local_count (leaf_clause variable)=3.
Proof. destruct variable;reflexivity. Qed.
Lemma leaf_head variable : head (leaf_clause variable)=invoke Scope [Var 0;unary (leaf_tag variable) (Var 1)].
Proof. destruct variable;reflexivity. Qed.
Lemma node_size q : local_count (node_clause q)=3.
Proof. destruct q;reflexivity. Qed.
Lemma node_head q : head (node_clause q)=invoke Scope [Var 0;binary (tag q) (Var 1) (Var 2)].
Proof. destruct q;reflexivity. Qed.
Definition leaf_natural G variable T n t (H:derives G (matrix (leaf_clause variable) T n t)) :
  derives G (fact (up 3 T) (up 3 n) Natural [Var 1;Var 2]).
Proof. destruct variable;match type of H with derives _ (matrix ?c _ _ _) =>
  exact (premise G c T n t 0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl H) end. Defined.
Definition leaf_guard G variable T n t (H:derives G (matrix (leaf_clause variable) T n t)) :
  derives G (condition variable (Var 0) (Var 2)).
Proof. destruct variable;[exact (and_left _ _ _ (tests G (leaf_clause true) T n t H))|apply eq_reflexivity]. Defined.
Definition first_scope G q T n t (H:derives G (matrix (node_clause q) T n t)) :
  derives G (fact (up 3 T) (up 3 n) Scope [Var 0;Var 1]).
Proof. destruct q;match type of H with derives _ (matrix ?c _ _ _) =>
  exact (premise G c T n t 0 Scope [Var 0;Var 1] ltac:(cbn;lia) eq_refl H) end. Defined.
Definition second_scope G q T n t (H:derives G (matrix (node_clause q) T n t)) :
  derives G (fact (up 3 T) (up 3 n) Scope [next q (Var 0);Var 2]).
Proof. destruct q;match type of H with derives _ (matrix ?c _ _ _) =>
  match goal with |-derives _ (fact _ _ Scope ?args) =>
    exact (premise G c T n t 1 Scope args ltac:(cbn;lia) eq_refl H) end end. Defined.
End ArithmeticScopeClauseViews.
Print Assumptions ArithmeticScopeClauseViews.leaf_natural.
Print Assumptions ArithmeticScopeClauseViews.leaf_guard.
Print Assumptions ArithmeticScopeClauseViews.first_scope.
Print Assumptions ArithmeticScopeClauseViews.second_scope.
