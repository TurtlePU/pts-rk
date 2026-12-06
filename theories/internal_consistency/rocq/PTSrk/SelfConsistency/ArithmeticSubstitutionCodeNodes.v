(** Affine substitution envelopes for both annotated child calls. Child
    counts and scopes are inverted from the original input certificates. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticProductComparison ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSetup ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSyntax ArithmeticScopeViews ArithmeticRawExponentBudget.
Module ArithmeticSubstitutionCodeNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticSubstitutionCodeSetup.ArithmeticSubstitutionCodeSetup.
Import ArithmeticSubstitutionCodeSyntax.ArithmeticSubstitutionCodeSyntax.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition node_values G W R N H K b C q t n k a a' x y u v s i j e f
 (HM:derives G (models W R N H K b C))
 (HP:derives G (before (property W R N H K b C) t))
 (DX:derives G (Le (Succ x) t)) (DY:derives G (Le (Succ y) t))
 (HI:derives G (inputs W R N H K b C (binary (tag q) x y) n k a (binary (tag q) u v) s e))
 (FX:derives G (fact R (Succ W) Substitute [k;a;x;u]))
 (FY:derives G (fact R (Succ W) Substitute [next q k;a';y;v]))
 (AC:derives G (ArithmeticTermNodesProgram.fact N H a' b))
 (AS:derives G (fact R (Succ W) Scope [next q n;a']))
 (AE:derives G (envelope f a'))
 (EF:derives G (Le e f)) (FF:derives G (Le f (ArithmeticReplacementCodeBudget.gain (cost K b) e)))
 (IP:derives G (ArithmeticTermNodesViews.point N H s x y i j)) :
 derives G (result K b e s (binary (tag q) u v)).
Proof.
 pose proof (and_left _ _ _ IP) as ES.
 pose proof (inputs_s G W R N H K b C _ n k a _ s e _ ES HI) as HJ.
 pose proof (ArithmeticScopeViews.node_children G q W R (Succ n) x y
  (syntax_model G W R N H K b C HM) (data_source_scope G W R N H K b C _ n k a _ s e HI)) as HS.
 assert (SY:derives G (fact R (Succ W) Scope [Succ (next q n);y])).
 { destruct q;exact (and_right _ _ _ HS). }
 eapply result_equal;[apply symmetry;exact ES|apply eq_reflexivity|].
 eapply ArithmeticReplacementCodeBudget.node;[apply cost_floor|exact FF| |].
 - eapply prior;[exact HP|exact DX|].
   apply and_intro;[eapply and_left;eapply and_right;exact IP|].
   apply and_intro;[exact (data_argument_count G W R N H K b C _ n k a _ s e HI)|].
   apply and_intro;[exact (and_left _ _ _ HS)|].
   apply and_intro;[exact (data_argument_scope G W R N H K b C _ n k a _ s e HI)|].
   apply and_intro;[exact FX|].
   apply and_intro;[eapply transitive;[apply ArithmeticRawExponentBudget.child_first|exact (data_context G W R N H K b C _ n k a _ _ e HJ)]|].
   apply and_intro;[eapply ArithmeticReplacementCodeBudget.first_reserve;exact (data_reserve G W R N H K b C _ n k a _ _ e HJ)|].
   apply and_intro;[|exact (data_argument G W R N H K b C _ n k a _ s e HI)].
   eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,first_bound|exact (data_source G W R N H K b C _ n k a _ s e HI)].
 - eapply prior;[exact HP|exact DY|].
   apply and_intro;[eapply and_right;eapply and_right;exact IP|].
   apply and_intro;[exact AC|].
   apply and_intro;[exact SY|].
   apply and_intro;[exact AS|].
   apply and_intro;[exact FY|].
   apply and_intro;[eapply transitive;[apply ArithmeticRawExponentBudget.child_second|exact (data_context G W R N H K b C _ n k a _ _ e HJ)]|].
   apply and_intro;[eapply ArithmeticReplacementCodeBudget.second_reserve;[exact FF|exact (data_reserve G W R N H K b C _ n k a _ _ e HJ)]|].
   apply and_intro;[|exact AE].
   eapply enlarge;[exact EF|].
   eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,second_bound|exact (data_source G W R N H K b C _ n k a _ s e HI)].
Defined.
Definition node_result G W R N H K b C q t n k a a' x y u v s e f
 (HM:derives G (models W R N H K b C))
 (HP:derives G (before (property W R N H K b C) t))
 (DX:derives G (Le (Succ x) t)) (DY:derives G (Le (Succ y) t))
 (HI:derives G (inputs W R N H K b C (binary (tag q) x y) n k a (binary (tag q) u v) s e))
 (FX:derives G (fact R (Succ W) Substitute [k;a;x;u]))
 (FY:derives G (fact R (Succ W) Substitute [next q k;a';y;v]))
 (AC:derives G (ArithmeticTermNodesProgram.fact N H a' b))
 (AS:derives G (fact R (Succ W) Scope [next q n;a']))
 (AE:derives G (envelope f a'))
 (EF:derives G (Le e f)) (FF:derives G (Le f (ArithmeticReplacementCodeBudget.gain (cost K b) e))) :
 derives G (result K b e s (binary (tag q) u v)).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G q N H x y s
  (node_model G W R N H K b C HM) (data_source_count G W R N H K b C _ n k a _ s e HI)) as HV.
 pose proof (push 2 N G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 2 N G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [rename_term] in PHP.
 pose proof (push 2 N G _ DX) as PDX;unfold raise in PDX;cbn [rename_formula] in PDX;cbn [rename_term] in PDX.
 pose proof (push 2 N G _ DY) as PDY;unfold raise in PDY;cbn [rename_formula] in PDY;cbn [rename_term] in PDY.
 pose proof (push 2 N G _ HI) as PHI;unfold raise in PHI;rewrite inputs_rename,!binary_rename in PHI;cbn [rename_term] in PHI.
 pose proof (push 2 N G _ FX) as PFX;unfold raise in PFX;rewrite fact_rename in PFX;cbn [map] in PFX;cbn [rename_term] in PFX.
 pose proof (push 2 N G _ FY) as PFY;unfold raise in PFY;rewrite fact_rename in PFY;cbn [map] in PFY;rewrite next_rename in PFY;cbn [rename_term] in PFY.
 pose proof (push 2 N G _ AC) as PAC;unfold raise in PAC;rewrite ArithmeticTermNodesProgram.fact_rename in PAC;cbn [rename_term] in PAC.
 pose proof (push 2 N G _ AS) as PAS;unfold raise in PAS;rewrite fact_rename in PAS;cbn [map] in PAS;rewrite next_rename in PAS;cbn [rename_term] in PAS.
 pose proof (push 2 N G _ AE) as PAE;unfold raise in PAE;rewrite envelope_rename in PAE;cbn [rename_term] in PAE.
 pose proof (push 2 N G _ EF) as PEF;unfold raise in PEF;cbn [rename_formula] in PEF;cbn [rename_term] in PEF.
 pose proof (push 2 N G _ FF) as PFF;unfold raise in PFF;cbn [rename_formula] in PFF;rewrite ArithmeticReplacementCodeBudget.gain_rename,cost_rename in PFF;cbn [rename_term] in PFF.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename,binary_rename.
 eapply node_values;[relax PHM|relax PHP|relax PDX|relax PDY|relax PHI|relax PFX|relax PFY|relax PAC|relax PAS|relax PAE|relax PEF|relax PFF|apply here].
Defined.
End ArithmeticSubstitutionCodeNodes.
Print Assumptions ArithmeticSubstitutionCodeNodes.node_result.
