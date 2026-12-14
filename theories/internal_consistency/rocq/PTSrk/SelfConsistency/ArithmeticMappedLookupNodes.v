(** Construct zero and successor lookup witnesses from the pointwise map
    of an extended environment; destination subterm bounds follow from its code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticDigitSubstitution ArithmeticEnvironmentMapView ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction.
Module ArithmeticMappedLookupNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticMappedLookupSyntax.ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction.ArithmeticMappedLookupConstruction.
Definition zero_case G P Y U k E a F (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) (BF:derives G (Le F (worker_bound P)))
 (HS:derives G (mapped P k (binary GExtend E a) F)) : derives G (certificate P Y U k F Zero a).
Proof.
 pose proof (push 2 (map_bound P) G _ MT) as PT;unfold raise in PT;rewrite output_model_rename in PT.
 pose proof (push 2 (map_bound P) G _ CY) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 2 (map_bound P) G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
 pose proof (ArithmeticEnvironmentMapView.node_view G (map_bound P) (completion_table P) (Succ (completion_bound P)) (map_table P) k E a F (map_model G P HM) HS) as HV.
 unfold ArithmeticEnvironmentMapView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite certificate_rename;cbn [rename_term].
 eapply environment_equal;[apply symmetry;eapply and_left;apply here|].
 eapply (zero_value _ (up_parameters 2 P));[apply under;exact PT|apply under;exact PC| | |].
 - eapply left_equality;[eapply and_left;apply here|apply under;exact PF].
 - eapply entry_bound;[eapply and_left;apply here|apply under;exact PF].
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition successor_case G P Y U k E a F i u (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) (BF:derives G (Le F (worker_bound P)))
 (BI:derives G (Le (Succ i) (worker_bound P))) (HP:derives G (at_code P Y U k E))
 (HG:derives G (get P E i u))
 (HS:derives G (mapped P k (binary GExtend E a) F)) : derives G (certificate P Y U k F (Succ i) u).
Proof.
 pose proof (push 2 (map_bound P) G _ MT) as PT;unfold raise in PT;rewrite output_model_rename in PT.
 pose proof (push 2 (map_bound P) G _ CY) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 2 (map_bound P) G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
 pose proof (push 2 (map_bound P) G _ BI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
 pose proof (push 2 (map_bound P) G _ HP) as PP;unfold raise in PP;rewrite at_rename in PP.
 pose proof (push 2 (map_bound P) G _ HG) as PG;unfold raise in PG;rewrite get_rename in PG.
 pose proof (ArithmeticEnvironmentMapView.node_view G (map_bound P) (completion_table P) (Succ (completion_bound P)) (map_table P) k E a F (map_model G P HM) HS) as HV.
 unfold ArithmeticEnvironmentMapView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite certificate_rename;cbn [rename_term].
 eapply environment_equal;[apply symmetry;eapply and_left;apply here|].
 eapply (successor_value _ (up_parameters 2 P));[apply under;exact PT|apply under;exact PC| |apply under;exact PI|].
 - eapply left_equality;[eapply and_left;apply here|apply under;exact PF].
 - eapply use_at;[apply under;exact PP| | |apply under;exact PG].
   + eapply parent_bound;[eapply and_left;apply here|apply under;exact PF].
   + eapply and_left;eapply and_right;apply here.
Defined.
End ArithmeticMappedLookupNodes.
Print Assumptions ArithmeticMappedLookupNodes.zero_case.
Print Assumptions ArithmeticMappedLookupNodes.successor_case.
