(** Determinacy of substitution from actual Push uniqueness and replacement. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticPushEnvironmentFunctionality ArithmeticHereditaryFacts.

Module ArithmeticHereditaryFunctionSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryFunctionSetup.ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax.ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant.ArithmeticHereditaryFunctionInvariant.
Definition substitution_value G P r m n t u v E w (HM:derives G (conditions P))
  (HP:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Push) [m;n;u;E]))
  (HI:derives G (replace_result P r (Add m n) E t v))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;m;n;t;u;w])) : derives G (Eq v w).
Proof.
  pose proof (push 7 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 7 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite fact_rename in PP;cbn [map] in PP.
  pose proof (push 7 (worker_bound P) G _ HI) as PI;unfold raise in PI;rewrite replace_result_rename in PI;cbn [rename_term] in PI.
  eapply ArithmeticHereditaryFacts.cases;[|exact (worker_model G P HM)|exact HF].
  split;[|exact tt].
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm)
      [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;m;n;t;u;w] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm)
      [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;m;n;t;u;w] 1 eq_refl (here _ _)) as EM;
    pose proof (argument C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm)
      [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;m;n;t;u;w] 2 eq_refl (here _ _)) as EN;
    pose proof (argument C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm)
      [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;m;n;t;u;w] 3 eq_refl (here _ _)) as ET;
    pose proof (argument C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm)
      [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;m;n;t;u;w] 4 eq_refl (here _ _)) as EU;
    pose proof (argument C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm)
      [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;m;n;t;u;w] 5 eq_refl (here _ _)) as EV;
    pose proof (recursive_premise C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query SubstituteForm [r;m;n;t;u;w]) 0 (slot Push) [Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as RP;
    pose proof (recursive_premise C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query SubstituteForm [r;m;n;t;u;w]) 1 (slot Replace) [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as RR end.
  cbn [nth] in ER,EM,EN,ET,EU,EV.
  match goal with |-derives ?C _=>
    assert (P2:derives C (fact (up 7 (worker_table P)) (Succ (up 7 (worker_bound P))) (slot Push) [up 7 m;up 7 n;up 7 u;Var 6])) by
      (eapply transport;[|exact RP];split;[exact EM|split;[exact EN|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]]);
    pose proof (ArithmeticPushEnvironmentFunctionality.push_unique C _ _ _ _ (up 7 m) (up 7 n) (up 7 u) (up 7 E) (Var 6)
      (original_model C (up_parameters 7 P) (under _ _ _ PM)) (worker_model C (up_parameters 7 P) (under _ _ _ PM)) (under _ _ _ PP) P2) as UE;
    assert (R2:derives C (fact (up 7 (worker_table P)) (Succ (up 7 (worker_bound P))) (slot Replace) [up 7 r;Add (up 7 m) (up 7 n);up 7 E;up 7 t;Var 5])) by
      (eapply transport;[|exact RR];split;[exact ER|split;[apply addition;[exact EM|exact EN]|split;[apply symmetry;exact UE|split;[exact ET|split;[apply eq_reflexivity|exact tt]]]]]);
    pose proof (replace_use C (up_parameters 7 P) (up 7 r) (Add (up 7 m) (up 7 n)) (up 7 E) (up 7 t) (up 7 v) (Var 5) (under _ _ _ PI) R2) as UV end.
  exact (transitivity _ _ _ _ UV EV).
Defined.
End ArithmeticHereditaryFunctionSubstitution.
Print Assumptions ArithmeticHereditaryFunctionSubstitution.substitution_value.
