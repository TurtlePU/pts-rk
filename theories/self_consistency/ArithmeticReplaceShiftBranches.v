(** The binder coherence case retains the annotation, shifts both actual
    environments, and derives the lifted insertion from the two body facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryInversion ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax ArithmeticReplaceShiftOperations ArithmeticHereditaryFunctionBinder ArithmeticReplaceShiftLeaves ArithmeticReplaceShiftBinder ArithmeticReplaceShiftNodes.
Module ArithmeticReplaceShiftBranches.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticReplaceShiftSetup.ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax.ArithmeticReplaceShiftSyntax ArithmeticReplaceShiftOperations.ArithmeticReplaceShiftOperations.
Import ArithmeticReplaceShiftBinder.ArithmeticReplaceShiftBinder.
Definition sort_branch G P r n E x u k F s v (HM:derives G (conditions P))
  (HS:derives G (shifted P k x s)) (HI:derives G (inserted P k E F))
  (HT:derives G (replace P r n F s v)) :
  branch replace_sort G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) (Eq u v).
Proof.
  pose proof (push 4 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
  pose proof (push 4 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
  pose proof (push 4 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
  pose proof (push 4 (worker_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite replace_rename in PHT.
  unfold branch;unfold raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C replace_sort (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [r;n;E;x;u] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C replace_sort (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [r;n;E;x;u] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C replace_sort (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [r;n;E;x;u] 2 eq_refl (here _ _)) as EE;
    pose proof (argument C replace_sort (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [r;n;E;x;u] 3 eq_refl (here _ _)) as EX;
    pose proof (argument C replace_sort (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [r;n;E;x;u] 4 eq_refl (here _ _)) as EU end.
  cbn [nth] in ER,EN,EE,EX,EU.
  match goal with |-derives ?C _=>
    assert (SH:derives C (shifted (up_parameters 4 P) (up 4 k) (unary TSort (Var 3)) (up 4 s))) by
      (eapply transport;[|apply under;exact PHS];split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply eq_reflexivity|exact tt]]]);
    assert (IN:derives C (inserted (up_parameters 4 P) (up 4 k) (Var 2) (up 4 F))) by
      (eapply transport;[|apply under;exact PHI];split;[apply eq_reflexivity|split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]]]);
    assert (TR:derives C (replace (up_parameters 4 P) (Var 0) (Var 1) (up 4 F) (up 4 s) (up 4 v))) by
      (eapply transport;[|apply under;exact PHT];split;[apply symmetry;exact ER|split;[apply symmetry;exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]) end.
  eapply transitivity;[apply symmetry;exact EU|].
  exact (ArithmeticReplaceShiftLeaves.sort_value _ (up_parameters 4 P) (Var 0) (Var 1) (up 4 F) (up 4 k) (Var 3) (up 4 s) (up 4 v) (under _ _ _ PHM) SH TR).
Defined.
Definition variable_branch G P r n E x u k F s v (HM:derives G (conditions P))
  (HS:derives G (shifted P k x s)) (HI:derives G (inserted P k E F))
  (HT:derives G (replace P r n F s v)) :
  branch replace_variable G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) (Eq u v).
Proof.
  pose proof (push 6 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
  pose proof (push 6 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
  pose proof (push 6 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
  pose proof (push 6 (worker_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite replace_rename in PHT.
  unfold branch;unfold raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;x;u] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;x;u] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;x;u] 2 eq_refl (here _ _)) as EE;
    pose proof (argument C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;x;u] 3 eq_refl (here _ _)) as EX;
    pose proof (argument C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;x;u] 4 eq_refl (here _ _)) as EU;
    pose proof (recursive_premise C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u])
      0 (slot EnvGet) [Var 2;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HG;
    pose proof (external_premise C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u])
      0 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HN end.
  cbn [nth] in ER,EN,EE,EX,EU.
  match goal with |-derives ?C _=>
    assert (SH:derives C (shifted (up_parameters 6 P) (up 6 k) (unary TVar (Var 3)) (up 6 s))) by
      (eapply transport;[|apply under;exact PHS];split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply eq_reflexivity|exact tt]]]);
    assert (IN:derives C (inserted (up_parameters 6 P) (up 6 k) (Var 2) (up 6 F))) by
      (eapply transport;[|apply under;exact PHI];split;[apply eq_reflexivity|split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]]]);
    assert (TR:derives C (replace (up_parameters 6 P) (Var 0) (Var 1) (up 6 F) (up 6 s) (up 6 v))) by
      (eapply transport;[|apply under;exact PHT];split;[apply symmetry;exact ER|split;[apply symmetry;exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]) end.
  eapply transitivity;[apply symmetry;exact EU|].
  exact (ArithmeticReplaceShiftLeaves.variable_value _ (up_parameters 6 P) (Var 0) (Var 1) (Var 2) (up 6 F) (Var 3) (Var 4) (Var 5) (up 6 k) (up 6 s) (up 6 v) (under _ _ _ PHM) HN HG SH IN TR).
Defined.
Definition binder_branch G P lam r n E x u k F s v (HM:derives G (conditions P))
  (HP:derives G (before (property P) x))
  (HS:derives G (shifted P k x s)) (HI:derives G (inserted P k E F))
  (HT:derives G (replace P r n F s v)) :
  branch (replace_binder (binder_tag lam)) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) (Eq u v).
Proof.
  pose proof (push 8 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
  pose proof (push 8 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
  pose proof (push 8 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
  pose proof (push 8 (worker_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite replace_rename in PHT.
  pose proof (push 8 (worker_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
  unfold branch;rewrite binder_size;unfold raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;E;x;u] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;E;x;u] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;E;x;u] 2 eq_refl (here _ _)) as EE;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;E;x;u] 3 eq_refl (here _ _)) as EX;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;E;x;u] 4 eq_refl (here _ _)) as EU;
    pose proof (recursive_premise C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u])
      0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
    pose proof (recursive_premise C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u])
      1 (slot EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
    pose proof (recursive_premise C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u])
      2 (slot Replace) [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HB end.
  rewrite binder_size in ER,EN,EE,EX,EU,HA,HX,HB.
  cbn [nth] in ER,EN,EE,EX,EU.
  match goal with |-derives ?C _=>
    assert (SH:derives C (shifted (up_parameters 8 P) (up 8 k) (binary (binder_tag lam) (Var 3) (Var 4)) (up 8 s))) by
      (eapply transport;[|apply under;exact PHS];split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply eq_reflexivity|exact tt]]]);
    assert (IN:derives C (inserted (up_parameters 8 P) (up 8 k) (Var 2) (up 8 F))) by
      (eapply transport;[|apply under;exact PHI];split;[apply eq_reflexivity|split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]]]);
    assert (TR:derives C (replace (up_parameters 8 P) (Var 0) (Var 1) (up 8 F) (up 8 s) (up 8 v))) by
      (eapply transport;[|apply under;exact PHT];split;[apply symmetry;exact ER|split;[apply symmetry;exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]) end.
  eapply transitivity;[apply symmetry;exact EU|].
  eapply (ArithmeticReplaceShiftNodes.binder_shifted _ (up_parameters 8 P) lam);
    [apply under;exact PHM| | |exact HA|exact HX|exact HB|exact IN|exact SH|exact TR].
  - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact EX|apply first_bound]].
  - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact EX|apply second_bound]].
Defined.
Definition application_branch G P r n E x u k F s v (HM:derives G (conditions P))
  (HP:derives G (before (property P) x))
  (HS:derives G (shifted P k x s)) (HI:derives G (inserted P k E F))
  (HT:derives G (replace P r n F s v)) :
  branch replace_application G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) (Eq u v).
Proof.
  pose proof (push 8 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
  pose proof (push 8 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
  pose proof (push 8 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
  pose proof (push 8 (worker_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite replace_rename in PHT.
  pose proof (push 8 (worker_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
  unfold branch;unfold raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;x;u] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;x;u] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;x;u] 2 eq_refl (here _ _)) as EE;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;x;u] 3 eq_refl (here _ _)) as EX;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;x;u] 4 eq_refl (here _ _)) as EU;
    pose proof (recursive_premise C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u])
      0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HF;
    pose proof (recursive_premise C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u])
      1 (slot Replace) [Var 0;Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HU;
    pose proof (recursive_premise C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u])
      2 (slot Apply) [Var 0;Var 1;Var 5;Var 6;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as HA end.
  cbn [nth] in ER,EN,EE,EX,EU.
  match goal with |-derives ?C _=>
    assert (SH:derives C (shifted (up_parameters 8 P) (up 8 k) (binary TApp (Var 3) (Var 4)) (up 8 s))) by
      (eapply transport;[|apply under;exact PHS];split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply eq_reflexivity|exact tt]]]);
    assert (IN:derives C (inserted (up_parameters 8 P) (up 8 k) (Var 2) (up 8 F))) by
      (eapply transport;[|apply under;exact PHI];split;[apply eq_reflexivity|split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]]]);
    assert (TR:derives C (replace (up_parameters 8 P) (Var 0) (Var 1) (up 8 F) (up 8 s) (up 8 v))) by
      (eapply transport;[|apply under;exact PHT];split;[apply symmetry;exact ER|split;[apply symmetry;exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]) end.
  eapply transitivity;[apply symmetry;exact EU|].
  eapply (ArithmeticReplaceShiftNodes.application_shifted _ (up_parameters 8 P));
    [apply under;exact PHM| | |exact HF|exact HU|exact IN|exact HA|exact SH|exact TR].
  - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact EX|apply first_bound]].
  - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact EX|apply second_bound]].
Defined.
End ArithmeticReplaceShiftBranches.
Print Assumptions ArithmeticReplaceShiftBranches.binder_branch.
Print Assumptions ArithmeticReplaceShiftBranches.application_branch.
