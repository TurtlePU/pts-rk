(** Literal second-derivation inversion for hereditary leaves and neutral application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant.
Module ArithmeticHereditaryFunctionLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryFunctionSetup.ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax.ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant.ArithmeticHereditaryFunctionInvariant.
Definition sort_value G P r n E a v (HM:derives G (conditions P))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;unary TSort a;v])) :
  derives G (Eq (unary TSort a) v).
Proof.
  eapply run;[|exact (replace_invert G TSort _ _ _ _ _ r n E a v (worker_model G P HM) HF)].
  split;[|exact tt].
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C replace_sort (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [r;n;E;unary TSort a;v] 3 eq_refl (here _ _)) as HE;
    pose proof (argument C replace_sort (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [r;n;E;unary TSort a;v] 4 eq_refl (here _ _)) as HV end.
  exact (transitivity _ _ _ _ (symmetry _ _ _ HE) HV).
Defined.
Definition variable_value G P r n E a i u v (HM:derives G (conditions P))
  (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
  (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;unary TVar a;v])) : derives G (Eq u v).
Proof.
  pose proof (push 6 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 6 (worker_bound P) G _ HN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map] in PN.
  pose proof (push 6 (worker_bound P) G _ HG) as PG;unfold raise in PG;rewrite fact_rename in PG;cbn [map] in PG.
  eapply run;[|exact (replace_invert G TVar _ _ _ _ _ r n E a v (worker_model G P HM) HF)].
  split;[|exact tt].
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;unary TVar a;v] 2 eq_refl (here _ _)) as HE;
    pose proof (argument C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;unary TVar a;v] 3 eq_refl (here _ _)) as HA;
    pose proof (argument C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;unary TVar a;v] 4 eq_refl (here _ _)) as HV;
    pose proof (recursive_premise C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;E;unary TVar a;v]) 0 (slot EnvGet) [Var 2;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
    pose proof (external_premise C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;E;unary TVar a;v]) 0 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HY end.
  cbn [nth] in HA;unfold up in HA;rewrite unary_rename in HA.
  pose proof (unary_injective _ TVar _ _ HA) as EA.
  match goal with |-derives ?C _=>
    assert (NI:derives C (fact (up 6 (syntax_table P)) (Succ (up 6 (syntax_bound P))) Natural [up 6 a;Var 4])) by
      (eapply transport;[|exact HY];split;[exact EA|split;[apply eq_reflexivity|exact tt]]);
    pose proof (ArithmeticNaturalFunctionality.natural_unique C _ _ (up 6 a) (up 6 i) (Var 4)
      (original_model C (up_parameters 6 P) (under _ _ _ PM)) (under _ _ _ PN) NI) as EI;
    assert (GI:derives C (fact (up 6 (worker_table P)) (Succ (up 6 (worker_bound P))) (slot EnvGet) [up 6 E;up 6 i;Var 5])) by
      (eapply transport;[|exact HX];split;[exact HE|split;[apply symmetry;exact EI|split;[apply eq_reflexivity|exact tt]]]);
    pose proof (ArithmeticEnvironmentLookupFunctionality.lookup_unique C _ _ _ _ (up 6 E) (up 6 i) (up 6 u) (Var 5)
      (worker_model C (up_parameters 6 P) (under _ _ _ PM)) (under _ _ _ PG) GI) as EU end.
  exact (transitivity _ _ _ _ EU HV).
Defined.
Definition neutral_leaf_branch G P tg r n f u v :
  branch (apply_leaf tg) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
    (query Apply [r;n;unary tg f;u;v]) (Eq (binary TApp (unary tg f) u) v).
Proof.
  unfold branch,raise;cbn [rename_formula];rewrite binary_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (apply_leaf tg) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Var 0;Var 1;unary tg (Var 2);Var 3;binary TApp (unary tg (Var 2)) (Var 3)] [r;n;unary tg f;u;v] 2 eq_refl (here _ _)) as HF;
    pose proof (argument C (apply_leaf tg) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Var 0;Var 1;unary tg (Var 2);Var 3;binary TApp (unary tg (Var 2)) (Var 3)] [r;n;unary tg f;u;v] 3 eq_refl (here _ _)) as HU;
    pose proof (argument C (apply_leaf tg) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Var 0;Var 1;unary tg (Var 2);Var 3;binary TApp (unary tg (Var 2)) (Var 3)] [r;n;unary tg f;u;v] 4 eq_refl (here _ _)) as HV end.
  eapply transitivity;[apply binary_equal;[apply symmetry;exact HF|apply symmetry;exact HU]|exact HV].
Defined.
Definition neutral_node_branch G P tg r n f u v :
  branch (apply_node tg) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
    (query Apply [r;n;unary tg f;u;v]) (Eq (binary TApp (unary tg f) u) v).
Proof.
  unfold branch,raise;cbn [rename_formula];rewrite binary_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (apply_node tg) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Var 0;Var 1;binary tg (Var 2) (Var 3);Var 4;binary TApp (binary tg (Var 2) (Var 3)) (Var 4)] [r;n;unary tg f;u;v] 2 eq_refl (here _ _)) as HF;
    pose proof (argument C (apply_node tg) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Var 0;Var 1;binary tg (Var 2) (Var 3);Var 4;binary TApp (binary tg (Var 2) (Var 3)) (Var 4)] [r;n;unary tg f;u;v] 3 eq_refl (here _ _)) as HU;
    pose proof (argument C (apply_node tg) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Var 0;Var 1;binary tg (Var 2) (Var 3);Var 4;binary TApp (binary tg (Var 2) (Var 3)) (Var 4)] [r;n;unary tg f;u;v] 4 eq_refl (here _ _)) as HV end.
  eapply transitivity;[apply binary_equal;[apply symmetry;exact HF|apply symmetry;exact HU]|exact HV].
Defined.
Definition neutral_value G P tg r n f u v (HD:tg<>TLam) (HM:derives G (conditions P))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;unary tg f;u;v])) :
  derives G (Eq (binary TApp (unary tg f) u) v).
Proof.
  eapply run;[|exact (apply_invert G tg _ _ _ _ _ r n f u v (worker_model G P HM) HF)].
  destruct tg;cbn [apply_cases];try exact tt;try (exfalso;apply HD;reflexivity);
    (split;[first [apply neutral_leaf_branch|apply neutral_node_branch]|exact tt]).
Defined.
End ArithmeticHereditaryFunctionLeaves.
Print Assumptions ArithmeticHereditaryFunctionLeaves.sort_value.
Print Assumptions ArithmeticHereditaryFunctionLeaves.variable_value.
Print Assumptions ArithmeticHereditaryFunctionLeaves.neutral_value.
