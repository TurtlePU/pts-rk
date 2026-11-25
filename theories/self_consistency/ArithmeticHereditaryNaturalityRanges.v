(** Bounded universal conclusions for the literal hereditary rule values. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode ArithmeticShiftConstructors.

From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode ArithmeticHereditaryNaturalitySorts ArithmeticHereditaryNaturalityVariables ArithmeticHereditaryNaturalityBinder ArithmeticHereditaryNaturalityApplication ArithmeticHereditaryNaturalityNodeValues ArithmeticHereditaryNaturalityNeutral ArithmeticHereditaryNaturalityBeta ArithmeticHereditaryNaturalitySubstitution.
Module ArithmeticHereditaryNaturalityRanges.
Import ArithmeticHereditaryNaturalityOperations.ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode ArithmeticHereditaryNaturalityBinder.ArithmeticHereditaryNaturalityBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.ArithmeticHereditaryNaturalityInvariant.
Ltac carry d := refine (weaken _ _ _ _ d);let x:=fresh "formula_arg" in let hx:=fresh "member_arg" in intros x hx;cbn [map In] in *;tauto.
Definition mapped_sort_range G P r n E a
 (HM:derives G (conditions P))
 (HS0:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a]))
 (BV:derives G (Le (unary TSort a) (worker_bound P)))
 : derives G (mapped_range P r n E (unary TSort a) (unary TSort a)).
Proof.
 pose proof (push 3 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHM;cbn [map rename_formula rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 3 (worker_bound P) G _ HS0) as PHS0;unfold raise in PHS0;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHS0;cbn [map rename_formula rename_term] in PHS0;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHS0;cbn [rename_term] in PHS0.
 pose proof (push 3 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBV;cbn [map rename_formula rename_term] in PBV;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBV;cbn [rename_term] in PBV.
 unfold mapped_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro.
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticHereditaryNaturalitySorts.mapped_sort _ (up_parameters 3 P));
 [carry PHM|apply under,under,here|carry PBV|carry PHS0|apply here].
Defined.
Definition mapped_variable_range G P r n E a i u
 (HM:derives G (conditions P))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 : derives G (mapped_range P r n E (unary TVar a) u).
Proof.
 pose proof (push 3 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHM;cbn [map rename_formula rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 3 (worker_bound P) G _ HN) as PHN;unfold raise in PHN;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHN;cbn [map rename_formula rename_term] in PHN;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHN;cbn [rename_term] in PHN.
 pose proof (push 3 (worker_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHG;cbn [map rename_formula rename_term] in PHG;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHG;cbn [rename_term] in PHG.
 unfold mapped_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro.
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticHereditaryNaturalityVariables.mapped_variable _ (up_parameters 3 P));
 [carry PHM|carry PHN|carry PHG|apply under,here|apply here].
Defined.
Definition mapped_binder_range G P lam r n E X a b a' b'
 (HM:derives G (conditions P))
 (HA:derives G (replace_result P r n E a a'))
 (HS:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (HB:derives G (replace_result P r (Succ n) (lifted X) b b'))
 (BV:derives G (Le (binary (binder_tag lam) a' b') (worker_bound P)))
 (BX:derives G (Le (lifted X) (worker_bound P)))
 : derives G (mapped_range P r n E (binary (binder_tag lam) a b) (binary (binder_tag lam) a' b')).
Proof.
 pose proof (push 3 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHM;cbn [map rename_formula rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 3 (worker_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHA;cbn [map rename_formula rename_term] in PHA;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHA;cbn [rename_term] in PHA.
 pose proof (push 3 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHS;cbn [map rename_formula rename_term] in PHS;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHS;cbn [rename_term] in PHS.
 pose proof (push 3 (worker_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHB;cbn [map rename_formula rename_term] in PHB;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHB;cbn [rename_term] in PHB.
 pose proof (push 3 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBV;cbn [map rename_formula rename_term] in PBV;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBV;cbn [rename_term] in PBV.
 pose proof (push 3 (worker_bound P) G _ BX) as PBX;unfold raise in PBX;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBX;cbn [map rename_formula rename_term] in PBX;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBX;cbn [rename_term] in PBX.
 unfold mapped_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro.
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticHereditaryNaturalityBinder.binder_value _ (up_parameters 3 P) false lam);
 [carry PHM|carry PHA|carry PHS|carry PHB|carry PBV|carry PBX|apply under,under,here|apply under,here|apply eq_reflexivity|apply eq_reflexivity|apply here].
Defined.
Definition mapped_application_range G P r n E f u f' u' v
 (HM:derives G (conditions P))
 (IF:derives G (replace_result P r n E f f'))
 (IU:derives G (replace_result P r n E u u'))
 (IA:derives G (apply_result P r n f' u' v))
 (BF:derives G (Le f' (worker_bound P)))
 (BU:derives G (Le u' (worker_bound P)))
 (BV:derives G (Le v (worker_bound P)))
 : derives G (mapped_range P r n E (binary TApp f u) v).
Proof.
 pose proof (push 3 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHM;cbn [map rename_formula rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 3 (worker_bound P) G _ IF) as PIF;unfold raise in PIF;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PIF;cbn [map rename_formula rename_term] in PIF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIF;cbn [rename_term] in PIF.
 pose proof (push 3 (worker_bound P) G _ IU) as PIU;unfold raise in PIU;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PIU;cbn [map rename_formula rename_term] in PIU;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIU;cbn [rename_term] in PIU.
 pose proof (push 3 (worker_bound P) G _ IA) as PIA;unfold raise in PIA;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PIA;cbn [map rename_formula rename_term] in PIA;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIA;cbn [rename_term] in PIA.
 pose proof (push 3 (worker_bound P) G _ BF) as PBF;unfold raise in PBF;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBF;cbn [map rename_formula rename_term] in PBF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBF;cbn [rename_term] in PBF.
 pose proof (push 3 (worker_bound P) G _ BU) as PBU;unfold raise in PBU;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBU;cbn [map rename_formula rename_term] in PBU;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBU;cbn [rename_term] in PBU.
 pose proof (push 3 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBV;cbn [map rename_formula rename_term] in PBV;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBV;cbn [rename_term] in PBV.
 unfold mapped_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro.
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticHereditaryNaturalityApplication.application_value _ (up_parameters 3 P) false);
 [carry PHM|carry PIF|carry PIU|carry PIA|carry PBF|carry PBU|carry PBV|apply under,under,here|apply under,here|apply eq_reflexivity|apply eq_reflexivity|apply here].
Defined.
Definition aligned_sort_range G P r n E a
 (HM:derives G (conditions P))
 (HS0:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a]))
 (BV:derives G (Le (unary TSort a) (worker_bound P)))
 : derives G (aligned_range P r n E (unary TSort a) (unary TSort a)).
Proof.
 pose proof (push 4 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHM;cbn [map rename_formula rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 4 (worker_bound P) G _ HS0) as PHS0;unfold raise in PHS0;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHS0;cbn [map rename_formula rename_term] in PHS0;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHS0;cbn [rename_term] in PHS0.
 pose proof (push 4 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBV;cbn [map rename_formula rename_term] in PBV;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBV;cbn [rename_term] in PBV.
 unfold aligned_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro.
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticHereditaryNaturalitySorts.aligned_sort _ (up_parameters 4 P));
 [carry PHM|apply under,under,under,here|carry PBV|carry PHS0|apply under,here|apply here].
Defined.
Definition aligned_variable_range G P r n E a i u
 (HM:derives G (conditions P))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 : derives G (aligned_range P r n E (unary TVar a) u).
Proof.
 pose proof (push 4 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHM;cbn [map rename_formula rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 4 (worker_bound P) G _ HN) as PHN;unfold raise in PHN;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHN;cbn [map rename_formula rename_term] in PHN;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHN;cbn [rename_term] in PHN.
 pose proof (push 4 (worker_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHG;cbn [map rename_formula rename_term] in PHG;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHG;cbn [rename_term] in PHG.
 unfold aligned_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro.
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticHereditaryNaturalityVariables.aligned_variable _ (up_parameters 4 P));
 [carry PHM|carry PHN|carry PHG|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition aligned_binder_range G P lam r n E X a b a' b'
 (HM:derives G (conditions P))
 (HA:derives G (replace_result P r n E a a'))
 (HS:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (HB:derives G (replace_result P r (Succ n) (lifted X) b b'))
 (BV:derives G (Le (binary (binder_tag lam) a' b') (worker_bound P)))
 (BX:derives G (Le (lifted X) (worker_bound P)))
 : derives G (aligned_range P r n E (binary (binder_tag lam) a b) (binary (binder_tag lam) a' b')).
Proof.
 pose proof (push 4 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHM;cbn [map rename_formula rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 4 (worker_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHA;cbn [map rename_formula rename_term] in PHA;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHA;cbn [rename_term] in PHA.
 pose proof (push 4 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHS;cbn [map rename_formula rename_term] in PHS;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHS;cbn [rename_term] in PHS.
 pose proof (push 4 (worker_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHB;cbn [map rename_formula rename_term] in PHB;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHB;cbn [rename_term] in PHB.
 pose proof (push 4 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBV;cbn [map rename_formula rename_term] in PBV;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBV;cbn [rename_term] in PBV.
 pose proof (push 4 (worker_bound P) G _ BX) as PBX;unfold raise in PBX;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBX;cbn [map rename_formula rename_term] in PBX;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBX;cbn [rename_term] in PBX.
 unfold aligned_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro.
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticHereditaryNaturalityNodeValues.aligned_binder _ (up_parameters 4 P) lam);
 [carry PHM|carry PHA|carry PHS|carry PHB|carry PBV|carry PBX|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition aligned_application_range G P r n E f u f' u' v
 (HM:derives G (conditions P))
 (IF:derives G (replace_result P r n E f f'))
 (IU:derives G (replace_result P r n E u u'))
 (IA:derives G (apply_result P r n f' u' v))
 (BF:derives G (Le f' (worker_bound P)))
 (BU:derives G (Le u' (worker_bound P)))
 (BV:derives G (Le v (worker_bound P)))
 : derives G (aligned_range P r n E (binary TApp f u) v).
Proof.
 pose proof (push 4 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHM;cbn [map rename_formula rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 4 (worker_bound P) G _ IF) as PIF;unfold raise in PIF;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PIF;cbn [map rename_formula rename_term] in PIF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIF;cbn [rename_term] in PIF.
 pose proof (push 4 (worker_bound P) G _ IU) as PIU;unfold raise in PIU;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PIU;cbn [map rename_formula rename_term] in PIU;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIU;cbn [rename_term] in PIU.
 pose proof (push 4 (worker_bound P) G _ IA) as PIA;unfold raise in PIA;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PIA;cbn [map rename_formula rename_term] in PIA;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIA;cbn [rename_term] in PIA.
 pose proof (push 4 (worker_bound P) G _ BF) as PBF;unfold raise in PBF;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBF;cbn [map rename_formula rename_term] in PBF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBF;cbn [rename_term] in PBF.
 pose proof (push 4 (worker_bound P) G _ BU) as PBU;unfold raise in PBU;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBU;cbn [map rename_formula rename_term] in PBU;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBU;cbn [rename_term] in PBU.
 pose proof (push 4 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBV;cbn [map rename_formula rename_term] in PBV;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBV;cbn [rename_term] in PBV.
 unfold aligned_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro.
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticHereditaryNaturalityNodeValues.aligned_application _ (up_parameters 4 P));
 [carry PHM|carry PIF|carry PIU|carry PIA|carry PBF|carry PBU|carry PBV|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition neutral_range G P tg r n f u (HD:tg<>TLam)
 (HM:derives G (conditions P))
 (BV:derives G (Le (binary TApp (unary tg f) u) (worker_bound P)))
 : derives G (apply_range P r n (unary tg f) u (binary TApp (unary tg f) u)).
Proof.
 pose proof (push 4 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHM;cbn [map rename_formula rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 4 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBV;cbn [map rename_formula rename_term] in PBV;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBV;cbn [rename_term] in PBV.
 unfold apply_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro.
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticHereditaryNaturalityNeutral.neutral_value _ (up_parameters 4 P) tg);
 [exact HD|carry PHM|carry PBV|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition beta_range G P r n a t u v
 (HM:derives G (conditions P))
 (IB:derives G (substitute_result P r Zero n t u v))
 (BV:derives G (Le v (worker_bound P)))
 : derives G (apply_range P (Succ r) n (binary TLam a t) u v).
Proof.
 pose proof (push 4 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHM;cbn [map rename_formula rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 4 (worker_bound P) G _ IB) as PIB;unfold raise in PIB;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PIB;cbn [map rename_formula rename_term] in PIB;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIB;cbn [rename_term] in PIB.
 pose proof (push 4 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBV;cbn [map rename_formula rename_term] in PBV;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBV;cbn [rename_term] in PBV.
 unfold apply_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro.
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticHereditaryNaturalityBeta.beta_value _ (up_parameters 4 P));
 [carry PHM|carry PIB|carry PBV|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition substitution_range G P r m n t u v E
 (HM:derives G (conditions P))
 (HP:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Push) [m;n;u;E]))
 (IR:derives G (replace_result P r (Add m n) E t v))
 (BV:derives G (Le v (worker_bound P)))
 : derives G (substitute_range P r m n t u v).
Proof.
 pose proof (push 4 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHM;cbn [map rename_formula rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 4 (worker_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PHP;cbn [map rename_formula rename_term] in PHP;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHP;cbn [rename_term] in PHP.
 pose proof (push 4 (worker_bound P) G _ IR) as PIR;unfold raise in PIR;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PIR;cbn [map rename_formula rename_term] in PIR;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIR;cbn [rename_term] in PIR.
 pose proof (push 4 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;rewrite ?conditions_rename,?replace_result_rename,?apply_result_rename,?substitute_result_rename,?fact_rename in PBV;cbn [map rename_formula rename_term] in PBV;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBV;cbn [rename_term] in PBV.
 unfold substitute_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro.
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticHereditaryNaturalitySubstitution.substitution_value _ (up_parameters 4 P));
 [carry PHM|carry PHP|carry PIR|carry PBV|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
End ArithmeticHereditaryNaturalityRanges.
Print Assumptions ArithmeticHereditaryNaturalityRanges.aligned_binder_range.
Print Assumptions ArithmeticHereditaryNaturalityRanges.substitution_range.
