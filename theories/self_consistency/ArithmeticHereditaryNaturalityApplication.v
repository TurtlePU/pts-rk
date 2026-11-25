(** Application replacement for both input/environment modes, using the
    joint Apply naturality hypothesis on the actual recursive worker result. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode ArithmeticHereditaryNaturalityUse.
Module ArithmeticHereditaryNaturalityApplication.
Import ArithmeticHereditaryNaturalityOperations.ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.ArithmeticHereditaryNaturalityInvariant.
Definition application_value G P mode r n E f u f' u' v k F c d w (HM:derives G (conditions P))
 (HF:derives G (replace_result P r n E f f'))
 (HU:derives G (replace_result P r n E u u'))
 (HA:derives G (apply_result P r n f' u' v))
 (BF:derives G (Le f' (worker_bound P))) (BU:derives G (Le u' (worker_bound P))) (BV:derives G (Le v (worker_bound P)))
 (HK:derives G (Le k n)) (HE:derives G (environment mode P k E F))
 (HC:derives G (input mode P k f c)) (HD:derives G (input mode P k u d))
 (HX:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;binary TApp c d;w])) : derives G (shifted P k v w).
Proof.
 pose proof (push 8 (worker_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite replace_result_rename in PHF.
 pose proof (push 8 (worker_bound P) G _ HU) as PHU;unfold raise in PHU;rewrite replace_result_rename in PHU.
 pose proof (push 8 (worker_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite apply_result_rename in PHA.
 pose proof (push 8 (worker_bound P) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF.
 pose proof (push 8 (worker_bound P) G _ BU) as PBU;unfold raise in PBU;cbn [rename_formula] in PBU.
 pose proof (push 8 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;cbn [rename_formula] in PBV.
 pose proof (push 8 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK.
 pose proof (push 8 (worker_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite environment_rename in PHE.
 pose proof (push 8 (worker_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite input_rename in PHC.
 pose proof (push 8 (worker_bound P) G _ HD) as PHD;unfold raise in PHD;rewrite input_rename in PHD.
 eapply run;[|exact (replace_invert G TApp _ _ _ _ _ r (Succ n) F (pair_term c d) w (worker_model G P HM) HX)].
 split;[|exact tt].
 unfold branch,raise;rewrite shifted_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;Succ n;F;binary TApp c d;w] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;Succ n;F;binary TApp c d;w] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;Succ n;F;binary TApp c d;w] 2 eq_refl (here _ _)) as EE;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;Succ n;F;binary TApp c d;w] 3 eq_refl (here _ _)) as ET;
    pose proof (argument C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;Succ n;F;binary TApp c d;w] 4 eq_refl (here _ _)) as EV;
    pose proof (recursive_premise C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;Succ n;F;binary TApp c d;w]) 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as RF;
    pose proof (recursive_premise C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;Succ n;F;binary TApp c d;w]) 1 (slot Replace) [Var 0;Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as RU;
    pose proof (recursive_premise C replace_application (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;Succ n;F;binary TApp c d;w]) 2 (slot Apply) [Var 0;Var 1;Var 5;Var 6;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as RA end.
  cbn [nth] in ER,EN,EE,ET,EV;unfold up in ET;rewrite binary_rename in ET.
  pose proof (binary_first _ _ _ _ _ _ ET) as EF;pose proof (binary_second _ _ _ _ _ _ ET) as EU.
 match goal with |-derives ?C _=>
  assert (F2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot Replace) [up 8 r;Succ (up 8 n);up 8 F;up 8 c;Var 5])) by
   (eapply transport;[|exact RF];split;[exact ER|split;[exact EN|split;[exact EE|split;[exact EF|split;[apply eq_reflexivity|exact tt]]]]]);
  assert (U2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot Replace) [up 8 r;Succ (up 8 n);up 8 F;up 8 d;Var 6])) by
   (eapply transport;[|exact RU];split;[exact ER|split;[exact EN|split;[exact EE|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]]]);
  assert (A2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot Apply) [up 8 r;Succ (up 8 n);Var 5;Var 6;Var 7])) by
   (eapply transport;[|exact RA];split;[exact ER|split;[exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]);
  pose proof (replacement_use C mode (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 E) (up 8 f) (up 8 f') (up 8 k) (up 8 F) (up 8 c) (Var 5)
   (under _ _ _ PHF) (under _ _ _ PBF) (under _ _ _ PHK) (under _ _ _ PHE) (under _ _ _ PHC) F2) as UF;
  pose proof (replacement_use C mode (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 E) (up 8 u) (up 8 u') (up 8 k) (up 8 F) (up 8 d) (Var 6)
   (under _ _ _ PHU) (under _ _ _ PBU) (under _ _ _ PHK) (under _ _ _ PHE) (under _ _ _ PHD) U2) as UU;
  pose proof (ArithmeticHereditaryNaturalityUse.apply_use C (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 f') (up 8 u') (up 8 v) (up 8 k) (Var 5) (Var 6) (Var 7)
   (under _ _ _ PHA) (under _ _ _ PBV) (under _ _ _ PHK) UF UU A2) as UV
 end.
 eapply transport;[|exact UV];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EV|exact tt]]].
Defined.
End ArithmeticHereditaryNaturalityApplication.
Print Assumptions ArithmeticHereditaryNaturalityApplication.application_value.
