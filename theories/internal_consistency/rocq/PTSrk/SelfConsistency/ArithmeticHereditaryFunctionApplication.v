(** Determinacy of hereditary application and beta from actual child invariants. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant.
Module ArithmeticHereditaryFunctionApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryFunctionSetup.ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax.ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant.ArithmeticHereditaryFunctionInvariant.
Definition application_value G P r n E f u f' u' v w (HM:derives G (conditions P))
  (HF:derives G (replace_result P r n E f f'))
  (HU:derives G (replace_result P r n E u u'))
  (HA:derives G (apply_result P r n f' u' v))
  (HX:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;binary TApp f u;w])) : derives G (Eq v w).
Proof.
  pose proof (push 8 (worker_bound P) G _ HF) as PF;unfold raise in PF;rewrite replace_result_rename in PF.
  pose proof (push 8 (worker_bound P) G _ HU) as PU;unfold raise in PU;rewrite replace_result_rename in PU.
  pose proof (push 8 (worker_bound P) G _ HA) as PA;unfold raise in PA;rewrite apply_result_rename in PA.
  eapply run;[|exact (replace_invert G TApp _ _ _ _ _ r n E (pair_term f u) w (worker_model G P HM) HX)].
  split;[|exact tt].
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;binary TApp f u;w] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;binary TApp f u;w] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;binary TApp f u;w] 2 eq_refl (here _ _)) as EE;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;binary TApp f u;w] 3 eq_refl (here _ _)) as ET;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;binary TApp f u;w] 4 eq_refl (here _ _)) as EV;
    pose proof (recursive_premise C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;E;binary TApp f u;w]) 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as RF;
    pose proof (recursive_premise C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;E;binary TApp f u;w]) 1 (slot Replace) [Var 0;Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as RU;
    pose proof (recursive_premise C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;E;binary TApp f u;w]) 2 (slot Apply) [Var 0;Var 1;Var 5;Var 6;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as RA end.
  cbn [nth] in ER,EN,EE,ET,EV;unfold up in ET;rewrite binary_rename in ET.
  pose proof (binary_first _ _ _ _ _ _ ET) as EF;pose proof (binary_second _ _ _ _ _ _ ET) as EU.
  match goal with |-derives ?C _=>
    assert (F2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot Replace) [up 8 r;up 8 n;up 8 E;up 8 f;Var 5])) by
      (eapply transport;[|exact RF];split;[exact ER|split;[exact EN|split;[exact EE|split;[exact EF|split;[apply eq_reflexivity|exact tt]]]]]);
    pose proof (replace_use C (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 E) (up 8 f) (up 8 f') (Var 5) (under _ _ _ PF) F2) as UF;
    assert (U2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot Replace) [up 8 r;up 8 n;up 8 E;up 8 u;Var 6])) by
      (eapply transport;[|exact RU];split;[exact ER|split;[exact EN|split;[exact EE|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]]]);
    pose proof (replace_use C (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 E) (up 8 u) (up 8 u') (Var 6) (under _ _ _ PU) U2) as UU;
    assert (A2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot Apply) [up 8 r;up 8 n;up 8 f';up 8 u';Var 7])) by
      (eapply transport;[|exact RA];split;[exact ER|split;[exact EN|split;[apply symmetry;exact UF|split;[apply symmetry;exact UU|split;[apply eq_reflexivity|exact tt]]]]]);
    pose proof (apply_use C (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 f') (up 8 u') (up 8 v) (Var 7) (under _ _ _ PA) A2) as UV end.
  exact (transitivity _ _ _ _ UV EV).
Defined.
Definition beta_value G P r n a t u v w (HM:derives G (conditions P))
  (HI:derives G (substitute_result P r Zero n t u v))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [Succ r;n;binary TLam a t;u;w])) : derives G (Eq v w).
Proof.
  pose proof (push 6 (worker_bound P) G _ HI) as PI;unfold raise in PI;rewrite substitute_result_rename in PI;cbn [rename_term] in PI.
  eapply run;[|exact (apply_invert G TLam _ _ _ _ _ (Succ r) n (pair_term a t) u w (worker_model G P HM) HF)].
  split;[|exact tt].
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C apply_beta (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] [Succ r;n;binary TLam a t;u;w] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C apply_beta (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] [Succ r;n;binary TLam a t;u;w] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C apply_beta (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] [Succ r;n;binary TLam a t;u;w] 2 eq_refl (here _ _)) as ET;
    pose proof (argument C apply_beta (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] [Succ r;n;binary TLam a t;u;w] 3 eq_refl (here _ _)) as EU;
    pose proof (argument C apply_beta (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] [Succ r;n;binary TLam a t;u;w] 4 eq_refl (here _ _)) as EV;
    pose proof (recursive_premise C apply_beta (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Apply [Succ r;n;binary TLam a t;u;w]) 0 (slot SubstituteForm) [Var 0;Zero;Var 1;Var 3;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as RS end.
  cbn [nth] in ER,EN,ET,EU,EV;unfold up in ET,ER;rewrite binary_rename in ET;cbn [rename_term] in ER.
  pose proof (imp_elim _ _ _ (arithmetic _ _ (successor_injective _ _)) ER) as EA.
  pose proof (binary_second _ _ _ _ _ _ ET) as EB.
  match goal with |-derives ?C _=>
    assert (S2:derives C (fact (up 6 (worker_table P)) (Succ (up 6 (worker_bound P))) (slot SubstituteForm) [up 6 r;Zero;up 6 n;up 6 t;up 6 u;Var 5])) by
      (eapply transport;[|exact RS];split;[exact EA|split;[apply eq_reflexivity|split;[exact EN|split;[exact EB|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]]]]);
    pose proof (substitute_use C (up_parameters 6 P) (up 6 r) Zero (up 6 n) (up 6 t) (up 6 u) (up 6 v) (Var 5) (under _ _ _ PI) S2) as UV end.
  exact (transitivity _ _ _ _ UV EV).
Defined.
End ArithmeticHereditaryFunctionApplication.
Print Assumptions ArithmeticHereditaryFunctionApplication.application_value.
Print Assumptions ArithmeticHereditaryFunctionApplication.beta_value.
