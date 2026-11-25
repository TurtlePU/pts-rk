(** Mapped and aligned replacement at variables constructs the output Shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryFunctionSetup ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticInterchangeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNaturalityOperations ArithmeticMappedLookupAgreement ArithmeticAlignedLookupAgreement ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax.
Module ArithmeticHereditaryNaturalityVariables.
Import ArithmeticHereditaryNaturalityOperations.ArithmeticHereditaryNaturalityOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax.
Definition mapped_variable G P r n E F a i u k v (HM:derives G (conditions P))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 (HE:derives G (mapped P k E F))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;unary TVar a;v])) :
 derives G (shifted P k u v).
Proof.
 pose proof (variable_get G P r (Succ n) F a i v HM (export G P Natural [a;i] HM HN) HT) as HR.
 exact (ArithmeticMappedLookupAgreement.lookup_naturality G (base P) (lookup_bound P) (lookup_table P) k E F i u v
  (map_conditions G P HM) (lookup_model G P HM) (lookup_capacity G P HM) HE HG HR).
Defined.
Definition aligned_variable G P r n E F a i u k s v (HM:derives G (conditions P))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 (HK:derives G (Le k n)) (HE:derives G (aligned P (Succ k) k E F))
 (HS:derives G (shifted P (Succ k) (unary TVar a) s))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;s;v])) :
 derives G (shifted P k u v).
Proof.
 pose proof (target_cutoff G P Replace [r;Succ n;F;s;v] 1 n k eq_refl HK HT) as BK.
 pose proof (export G P Natural [a;i] HM HN) as HN0.
 pose proof (push 2 (completion_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (completion_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite fact_rename in PHG;cbn [map] in PHG.
 pose proof (push 2 (completion_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite aligned_rename in PHE;cbn [rename_term] in PHE.
 pose proof (push 2 (completion_bound P) G _ BK) as PBK;unfold raise in PBK;cbn [rename_formula rename_term] in PBK.
 pose proof (push 2 (completion_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite fact_rename in PHT;cbn [map rename_term] in PHT.
 pose proof (ArithmeticShiftIndexView.variable_view G (completion_bound P) (completion_table P) (Succ k) a i s (completion_model G P HM) HN0 HS) as HV.
 unfold ArithmeticShiftIndexViewSyntax.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite shifted_rename.
 eapply (ArithmeticAlignedLookupAgreement.lookup_naturality _ (base (up_parameters 2 P)) (up 2 (lookup_bound P)) (up 2 (lookup_table P)) (up 2 k) (Succ (up 2 k)) (up 2 E) (up 2 F) (up 2 i) (Var 0) (up 2 u) (up 2 v)).
 - eapply alignment_conditions;apply under;exact PHM.
 - eapply lookup_model;apply under;exact PHM.
 - eapply lookup_capacity;apply under;exact PHM.
 - apply under;exact PBK.
 - apply under;exact PHE.
 - apply under;exact PHG.
 - eapply (variable_get _ (up_parameters 2 P) (up 2 r) (Succ (up 2 n)) (up 2 F) (Var 1) (Var 0) (up 2 v));[apply under;exact PHM| |].
   + eapply and_left;eapply and_right;apply here.
   + eapply transport;[|apply under;exact PHT].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|exact tt]]]]].
 - eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticHereditaryNaturalityVariables.
Print Assumptions ArithmeticHereditaryNaturalityVariables.mapped_variable.
Print Assumptions ArithmeticHereditaryNaturalityVariables.aligned_variable.
