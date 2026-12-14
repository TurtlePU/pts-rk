(** Original Scope supplies the numeral needed to construct sort-output Shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryFunctionSetup ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticInterchangeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryFunctionLeaves ArithmeticConstructorInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticShiftConstructors ArithmeticOperationLeaves.
Module ArithmeticHereditaryNaturalitySorts.
Import ArithmeticHereditaryNaturalityOperations.ArithmeticHereditaryNaturalityOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax.
Definition sort_shift G P n a k (HM:derives G (conditions P)) (BK:derives G (Le k (worker_bound P)))
 (BA:derives G (Le (unary TSort a) (worker_bound P)))
 (HS:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a])) :
 derives G (shifted P k (unary TSort a) (unary TSort a)).
Proof.
 pose proof (push 3 (syntax_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 3 (syntax_bound P) G _ BK) as PBK;unfold raise in PBK;cbn [rename_formula] in PBK.
 pose proof (push 3 (syntax_bound P) G _ BA) as PBA;unfold raise in PBA;cbn [rename_formula] in PBA;rewrite unary_rename in PBA.
 eapply ArithmeticHornCases.run;[|exact (ArithmeticConstructorInversion.scope_invert G TSort (syntax_bound P) (syntax_table P) (Succ (syntax_bound P)) n a (original_model G P HM) HS)].
 split;[|exact tt].
 unfold ArithmeticHornCases.branch,raise;rewrite shifted_rename,!unary_rename.
 match goal with |-derives ?C _=>
  pose proof (ArithmeticClauseArguments.argument C scope_sort (syntax_table P) (Succ (syntax_bound P)) Scope [Var 0;unary TSort (Var 1)] [n;unary TSort a] 1 eq_refl (here _ _)) as EA;
  pose proof (ArithmeticClauseArguments.premise C scope_sort (syntax_table P) (Succ (syntax_bound P)) (invoke Scope [n;unary TSort a]) 0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HN
 end.
 cbn [nth] in EA;unfold up in EA;rewrite unary_rename in EA.
 eapply (ArithmeticShiftConstructors.copy _ false);[eapply completion_model;apply under;exact PHM| |apply eq_reflexivity|].
 - eapply (export _ (up_parameters 3 P));[apply under;exact PHM|].
   eapply transport;[|exact HN];split;[eapply unary_injective;exact EA|split;[apply eq_reflexivity|exact tt]].
 - eapply (shift_bound _ (up_parameters 3 P));[apply under;exact PHM|apply under;exact PBK|apply under;exact PBA|apply under;exact PBA].
Defined.
Definition mapped_sort G P r n F a k v (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (BA:derives G (Le (unary TSort a) (worker_bound P)))
 (HS:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a]))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;unary TSort a;v])) :
 derives G (shifted P k (unary TSort a) v).
Proof.
 pose proof (ArithmeticHereditaryFunctionLeaves.sort_value G (function_parameters P) r (Succ n) F a v (function_conditions G P HM) HT) as HE.
 eapply transport;[|eapply sort_shift;[exact HM| |exact BA|exact HS]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|exact tt]]].
 - apply forget_successor;exact (target_cutoff G P Replace [r;Succ n;F;unary TSort a;v] 1 n k eq_refl HK HT).
Defined.
Definition aligned_sort G P r n F a k s v (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (BA:derives G (Le (unary TSort a) (worker_bound P)))
 (HS:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a]))
 (HI:derives G (shifted P (Succ k) (unary TSort a) s))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;s;v])) :
 derives G (shifted P k (unary TSort a) v).
Proof.
 pose proof (ArithmeticOperationLeaves.shift_sort_value G (completion_bound P) (completion_table P) (Succ (completion_bound P)) (Succ k) a s (completion_model G P HM) HI) as HE.
 eapply mapped_sort;[exact HM|exact HK|exact BA|exact HS|].
 eapply transport;[|exact HT];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
End ArithmeticHereditaryNaturalitySorts.
Print Assumptions ArithmeticHereditaryNaturalitySorts.sort_shift.
Print Assumptions ArithmeticHereditaryNaturalitySorts.aligned_sort.
