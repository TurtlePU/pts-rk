(** Identity replacement at original sort and variable leaves. The variable
    index is recovered from the original Scope certificate and looked up. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
  ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticConstructorInversion ArithmeticScopeClauseViews ArithmeticScopeViews ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalConstructors ArithmeticNormalViews
  ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceOperations.
Module ArithmeticIdentityReplaceLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticTreeDeductions.ArithmeticTreeDeductions
  ArithmeticIdentityReplaceSetup.ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax.ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceOperations.ArithmeticIdentityReplaceOperations.
Definition sort_value G P r n E a (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HN:derives G (normal false P n (unary TSort a))) (HI:derives G (identity P n E)) : derives G (result P r n E (unary TSort a)).
Proof.
  eapply ArithmeticHereditaryConstructors.replace_sort;[exact (worker_model G P HM)| |exact (replace_head G false P r n E (unary TSort a) HM HR HN HI)].
  exact (ArithmeticNormalViews.leaf_scope G false (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) n a (normal_model G P HM) HN).
Defined.
Definition variable_case G P r n E a (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HN:derives G (normal false P n (unary TVar a))) (HI:derives G (identity P n E)) :
  ArithmeticHornCases.branch scope_variable G (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))
    (invoke Scope [n;unary TVar a]) (result P r n E (unary TVar a)).
Proof.
  pose proof (push 3 (syntax_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 3 (syntax_bound P) G _ HR) as PR;unfold raise in PR;cbn [rename_formula] in PR.
  pose proof (push 3 (syntax_bound P) G _ HN) as PN;unfold raise in PN;rewrite normal_rename,unary_rename in PN.
  pose proof (push 3 (syntax_bound P) G _ HI) as PI;unfold raise in PI;rewrite identity_rename in PI.
  unfold ArithmeticHornCases.branch,raise;rewrite result_rename,unary_rename.
  match goal with |-derives ?C _=>
    pose proof (ArithmeticClauseArguments.argument C scope_variable (syntax_table P) (Succ (syntax_bound P)) Scope
      [Var 0;unary TVar (Var 1)] [n;unary TVar a] 0 eq_refl (here _ _)) as HC;
    pose proof (ArithmeticClauseArguments.argument C scope_variable (syntax_table P) (Succ (syntax_bound P)) Scope
      [Var 0;unary TVar (Var 1)] [n;unary TVar a] 1 eq_refl (here _ _)) as HA;
    pose proof (ArithmeticScopeClauseViews.leaf_natural C true (syntax_table P) (Succ (syntax_bound P))
      (invoke Scope [n;unary TVar a]) (here _ _)) as HF;
    pose proof (ArithmeticScopeClauseViews.leaf_guard C true (syntax_table P) (Succ (syntax_bound P))
      (invoke Scope [n;unary TVar a]) (here _ _)) as HK end.
  cbn [nth] in HC,HA;unfold up in HA;rewrite unary_rename in HA.
  match goal with |-derives ?C _=>assert (NN:derives C (fact (up 3 (syntax_table P)) (Succ (up 3 (syntax_bound P))) Natural [up 3 a;Var 2])) by
    (eapply two_equal;[eapply unary_injective;exact HA|apply eq_reflexivity|exact HF]) end.
  eapply ArithmeticHereditaryConstructors.replace_variable.
  - exact (worker_model _ _ (under _ _ _ PM)).
  - eapply lookup;[relax PM|exact (normal_length _ false _ _ _ (under _ _ _ PN))|relax PI|exact NN|].
    eapply right_equality;[exact HC|exact HK].
  - exact NN.
  - eapply replace_head;[relax PM|relax PR|relax PN|relax PI].
Defined.
Definition variable_value G P r n E a (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HN:derives G (normal false P n (unary TVar a))) (HI:derives G (identity P n E)) : derives G (result P r n E (unary TVar a)).
Proof.
  pose proof (ArithmeticNormalViews.leaf_scope G true (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P)
    (Succ (normal_bound P)) n a (normal_model G P HM) HN) as HS.
  eapply ArithmeticHornCases.run;[|exact (ArithmeticConstructorInversion.scope_invert G TVar (syntax_bound P)
    (syntax_table P) (Succ (syntax_bound P)) n a (original_model G P HM) HS)].
  split;[exact (variable_case G P r n E a HM HR HN HI)|exact tt].
Defined.
Definition leaf_value G variable P r n E a (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HN:derives G (normal false P n (unary (ArithmeticNormalConstructors.leaf_tag variable) a))) (HI:derives G (identity P n E)) :
  derives G (result P r n E (unary (ArithmeticNormalConstructors.leaf_tag variable) a)).
Proof. destruct variable;[eapply variable_value|eapply sort_value];eassumption. Defined.
Definition leaf_step G variable P r n E t (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HN:derives G (normal false P n t)) (HI:derives G (identity P n E)) :
  ArithmeticRelativeHornCases.branch (ArithmeticNormalConstructors.leaf_clause variable) G (normal_bound P) (syntax_table P)
    (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.AtomicNormal [n;t]) (result P r n E t).
Proof.
  pose proof (push 2 (normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 2 (normal_bound P) G _ HR) as PR;unfold raise in PR;cbn [rename_formula] in PR.
  pose proof (push 2 (normal_bound P) G _ HN) as PN;unfold raise in PN;rewrite normal_rename in PN.
  pose proof (push 2 (normal_bound P) G _ HI) as PI;unfold raise in PI;rewrite identity_rename in PI.
  unfold ArithmeticRelativeHornCases.branch;rewrite ArithmeticNormalViews.leaf_size;unfold raise;rewrite result_rename.
  match goal with |-derives ?C _=>pose proof (ArithmeticRelativeHornArguments.argument C (ArithmeticNormalConstructors.leaf_clause variable)
    (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.AtomicNormal)
    [Var 0;unary (ArithmeticNormalConstructors.leaf_tag variable) (Var 1)] [n;t] 1 ltac:(destruct variable;reflexivity) (here _ _)) as HT end.
  cbn [nth] in HT;rewrite ArithmeticNormalViews.leaf_size in HT.
  eapply transport;[|eapply (leaf_value _ variable)];
    try (relax PM);try (relax PR);try (relax PI).
  - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HT|split;[exact HT|exact tt]]]]].
  - eapply transport;[|relax PN];split;[apply eq_reflexivity|split;[apply symmetry;exact HT|exact tt]].
Defined.
End ArithmeticIdentityReplaceLeaves.
Print Assumptions ArithmeticIdentityReplaceLeaves.variable_value.
