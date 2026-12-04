(** Literal original binary clause branches use strictly smaller annotated source codes. No recursive interchange premise survives outside the bounded induction hypothesis. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax ArithmeticSubstitutionInterchangeCarrier ArithmeticSubstitutionInterchangeNodeLinks ArithmeticSubstitutionNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionConstructors ArithmeticSubstitutionTransportLeaves ArithmeticScopeViews ArithmeticScopeWeakeningSteps ArithmeticShiftNodeSquare ArithmeticSubstitutionInterchangeNodes ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseArguments.
Module ArithmeticSubstitutionInterchangeNodeSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeSetup.ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax.ArithmeticSubstitutionInterchangeSyntax ArithmeticSubstitutionInterchangeCarrier.ArithmeticSubstitutionInterchangeCarrier ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHornCases.ArithmeticHornCases ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition node_step G P q n j k u v sv w t s x h (HM:derives G (conditions P))
 (HP:derives G (before (property P) t))
 (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (HS:derives G (scope P n t))
 (HU:derives G (scoped P (Succ n) u))
 (HV:derives G (scoped P n v))
 (Hsv:derives G (scoped P (Succ n) sv))
 (HR:derives G (shifted P j v sv))
 (HW:derives G (link P k v u w))
 (Hbound:derives G (Le (invoke Substitute [j;w;h;x]) (output_bound P)))
 (Hfirst:derives G (source P j u t s))
 (Hsecond:derives G (source P k v s x))
 (Hthird:derives G (source P (Succ k) sv t h)) :
 branch (ArithmeticSubstitutionBinaryConstructors.clause q) G (source_bound P) (source_table P) (Succ (source_bound P)) (invoke Substitute [j;u;t;s]) (output P j w h x).
Proof.
 set (l:=ArithmeticSubstitutionBinaryConstructors.size q).
 pose proof (push l (source_bound P) G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push l (source_bound P) G _ HP) as PHP;unfold raise in PHP;cbn [rename_formula] in PHP;rewrite before_rename,property_rename in PHP;cbn [rename_term map] in PHP.
 pose proof (push l (source_bound P) G _ HJ) as PHJ;unfold raise in PHJ;cbn [rename_formula] in PHJ;cbn [rename_term map] in PHJ.
 pose proof (push l (source_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (push l (source_bound P) G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula] in PHS;rewrite scope_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (push l (source_bound P) G _ HU) as PHU;unfold raise in PHU;cbn [rename_formula] in PHU;rewrite scoped_rename in PHU;cbn [rename_term map] in PHU.
 pose proof (push l (source_bound P) G _ HV) as PHV;unfold raise in PHV;cbn [rename_formula] in PHV;rewrite scoped_rename in PHV;cbn [rename_term map] in PHV.
 pose proof (push l (source_bound P) G _ Hsv) as PHsv;unfold raise in PHsv;cbn [rename_formula] in PHsv;rewrite scoped_rename in PHsv;cbn [rename_term map] in PHsv.
 pose proof (push l (source_bound P) G _ HR) as PHR;unfold raise in PHR;cbn [rename_formula] in PHR;rewrite shifted_rename in PHR;cbn [rename_term map] in PHR.
 pose proof (push l (source_bound P) G _ HW) as PHW;unfold raise in PHW;cbn [rename_formula] in PHW;rewrite link_rename in PHW;cbn [rename_term map] in PHW.
 pose proof (push l (source_bound P) G _ Hbound) as PHbound;unfold raise in PHbound;cbn [rename_formula] in PHbound;rewrite invoke_rename in PHbound;cbn [rename_term map] in PHbound.
 pose proof (push l (source_bound P) G _ Hfirst) as PHfirst;unfold raise in PHfirst;cbn [rename_formula] in PHfirst;rewrite source_rename in PHfirst;cbn [rename_term map] in PHfirst.
 pose proof (push l (source_bound P) G _ Hsecond) as PHsecond;unfold raise in PHsecond;cbn [rename_formula] in PHsecond;rewrite source_rename in PHsecond;cbn [rename_term map] in PHsecond.
 pose proof (push l (source_bound P) G _ Hthird) as PHthird;unfold raise in PHthird;cbn [rename_formula] in PHthird;rewrite source_rename in PHthird;cbn [rename_term map] in PHthird.
 unfold branch;rewrite ArithmeticSubstitutionBinaryConstructors.local_size;unfold raise;rewrite output_rename;fold l.
 match goal with |-derives ?C _=>pose proof (argument C (ArithmeticSubstitutionBinaryConstructors.clause q) (source_table P) (Succ (source_bound P)) Substitute
 [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [j;u;t;s] 2 (ArithmeticSubstitutionBinaryConstructors.head_exact q) (here _ _)) as HI end.
 rewrite ArithmeticSubstitutionBinaryConstructors.local_size in HI;fold l in HI;cbn [nth] in HI.
 eapply ArithmeticSubstitutionInterchangeNodes.node_complete;
 [relax PHM|relax PHJ|relax PHK| |relax PHU|relax PHV|relax PHsv|relax PHR|relax PHW| | |relax PHbound| |relax PHsecond|].
 - eapply transport;[|relax PHS]. split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]].
 - eapply prior_value;[relax PHP|eapply right_equality;[exact HI|apply first_bound]].
 - eapply prior_value;[relax PHP|eapply right_equality;[exact HI|apply second_bound]].
 - eapply transport;[|relax PHfirst]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|relax PHthird]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]]. Defined.

End ArithmeticSubstitutionInterchangeNodeSteps.
