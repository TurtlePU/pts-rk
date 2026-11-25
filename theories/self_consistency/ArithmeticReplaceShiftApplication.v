(** Application input coherence uses both child equalities and the already
    proved functionality of the actual hereditary application relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryInversion ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax ArithmeticReplaceShiftOperations ArithmeticHereditaryFunctionBinder.
Module ArithmeticReplaceShiftApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticReplaceShiftSetup.ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax.ArithmeticReplaceShiftSyntax ArithmeticReplaceShiftOperations.ArithmeticReplaceShiftOperations.
Definition application_value G P r n E F f u f' u' k s t v w (HM:derives G (conditions P))
  (IF:derives G (at_code P f)) (IU:derives G (at_code P u))
  (HF:derives G (replace P r n E f f')) (HU:derives G (replace P r n E u u'))
  (SF:derives G (shifted P k f s)) (SU:derives G (shifted P k u t))
  (HI:derives G (inserted P k E F))
  (HA:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;f';u';v]))
  (HT:derives G (replace P r n F (binary TApp s t) w)) : derives G (Eq v w).
Proof.
  pose proof (push 8 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
  pose proof (push 8 (worker_bound P) G _ IF) as PIF;unfold raise in PIF;rewrite at_rename in PIF.
  pose proof (push 8 (worker_bound P) G _ IU) as PIU;unfold raise in PIU;rewrite at_rename in PIU.
  pose proof (push 8 (worker_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite replace_rename in PHF.
  pose proof (push 8 (worker_bound P) G _ HU) as PHU;unfold raise in PHU;rewrite replace_rename in PHU.
  pose proof (push 8 (worker_bound P) G _ SF) as PSF;unfold raise in PSF;rewrite shifted_rename in PSF.
  pose proof (push 8 (worker_bound P) G _ SU) as PSU;unfold raise in PSU;rewrite shifted_rename in PSU.
  pose proof (push 8 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
  pose proof (push 8 (worker_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite fact_rename in PHA;cbn [map] in PHA.
  eapply run;[|exact (replace_invert G TApp _ _ _ _ _ r n F (pair_term s t) w (worker_model G P HM) HT)].
  split;[|exact tt].
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;F;binary TApp s t;w] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;F;binary TApp s t;w] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;F;binary TApp s t;w] 2 eq_refl (here _ _)) as EF;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;F;binary TApp s t;w] 3 eq_refl (here _ _)) as ET;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;F;binary TApp s t;w] 4 eq_refl (here _ _)) as EV;
    pose proof (recursive_premise C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;F;binary TApp s t;w]) 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as RF;
    pose proof (recursive_premise C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;F;binary TApp s t;w]) 1 (slot Replace) [Var 0;Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as RU;
    pose proof (recursive_premise C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;F;binary TApp s t;w]) 2 (slot Apply) [Var 0;Var 1;Var 5;Var 6;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as RA end.
  cbn [nth] in ER,EN,EF,ET,EV;unfold up in ET;rewrite binary_rename in ET.
  pose proof (binary_first _ _ _ _ _ _ ET) as ES;pose proof (binary_second _ _ _ _ _ _ ET) as EU.
  match goal with |-derives ?C _=>
    assert (F2:derives C (replace (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 F) (up 8 s) (Var 5))) by
      (eapply transport;[|exact RF];split;[exact ER|split;[exact EN|split;[exact EF|split;[exact ES|split;[apply eq_reflexivity|exact tt]]]]]);
    pose proof (use_at C (up_parameters 8 P) (up 8 f) (up 8 r) (up 8 n) (up 8 E) (up 8 f') (up 8 k) (up 8 F) (up 8 s) (Var 5)
      (under _ _ _ PHM) (under _ _ _ PIF) (under _ _ _ PHF) (under _ _ _ PSF) (under _ _ _ PHI) F2) as UF;
    assert (U2:derives C (replace (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 F) (up 8 t) (Var 6))) by
      (eapply transport;[|exact RU];split;[exact ER|split;[exact EN|split;[exact EF|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]]]);
    pose proof (use_at C (up_parameters 8 P) (up 8 u) (up 8 r) (up 8 n) (up 8 E) (up 8 u') (up 8 k) (up 8 F) (up 8 t) (Var 6)
      (under _ _ _ PHM) (under _ _ _ PIU) (under _ _ _ PHU) (under _ _ _ PSU) (under _ _ _ PHI) U2) as UU;
    assert (A2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot Apply) [up 8 r;up 8 n;up 8 f';up 8 u';Var 7])) by
      (eapply transport;[|exact RA];split;[exact ER|split;[exact EN|split;[apply symmetry;exact UF|split;[apply symmetry;exact UU|split;[apply eq_reflexivity|exact tt]]]]]);
    pose proof (ArithmeticReplaceShiftOperations.apply_unique C (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 f') (up 8 u')
      (up 8 v) (Var 7) (under _ _ _ PHM) (under _ _ _ PHA) A2) as UV end.
  exact (transitivity _ _ _ _ UV EV).
Defined.
End ArithmeticReplaceShiftApplication.
Print Assumptions ArithmeticReplaceShiftApplication.application_value.
