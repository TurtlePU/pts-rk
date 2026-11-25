(** Recover the actual shifted application and annotated lambda fields before applying offset beta transport. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier ArithmeticOffsetShiftNodeView ArithmeticWeakOffsetBetaValues ArithmeticNormalizedProgram.
Module ArithmeticWeakOffsetBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakOffsetSetup.ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax.ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier.ArithmeticWeakOffsetCarrier.
Definition with_application G P n k e ann body arg da du v a b f u
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HL:derives G (Le e (src_bound P)))
  (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [da]))
  (HE:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [du]))
  (HA:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;ann]))
  (HB:derives G (fact (src_original P) (Succ (src_bound P)) Scope [Succ n;body]))
  (HC:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;arg]))
  (HS:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;arg;body;v]))
  (HV:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;v]))
  (HY:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;e;v;b]))
  (IP:derives G (ArithmeticOffsetShiftNodeView.point AppNode (offset_table P) (Succ (offset_bound P)) k e (binary TLam ann body) arg a f u))
  (HW:derives G (Le (query WeakTarget [Add n e;a;binary SContract da du;b]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [Add n e;a;binary SContract da du;b]).
Proof.
  pose proof (ArithmeticOffsetShiftNodeView.node_view G LamNode (offset_bound P) (offset_syntax P) (Succ (offset_bound P)) (offset_table P) k e ann body f (offset_model G P HM) (and_left _ _ _ (and_right _ _ _ IP))) as HLam.
  pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
  pose proof (push 2 (offset_bound P) G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 (offset_bound P) G _ HL) as PHL;unfold raise in PHL.
  pose proof (push 2 (offset_bound P) G _ HD) as PHD;unfold raise in PHD. rewrite fact_rename in PHD;cbn [map rename_term] in PHD.
  pose proof (push 2 (offset_bound P) G _ HE) as PHE;unfold raise in PHE. rewrite fact_rename in PHE;cbn [map rename_term] in PHE.
  pose proof (push 2 (offset_bound P) G _ HA) as PHA;unfold raise in PHA. rewrite fact_rename in PHA;cbn [map rename_term] in PHA.
  pose proof (push 2 (offset_bound P) G _ HB) as PHB;unfold raise in PHB. rewrite fact_rename in PHB;cbn [map rename_term] in PHB.
  pose proof (push 2 (offset_bound P) G _ HC) as PHC;unfold raise in PHC. rewrite fact_rename in PHC;cbn [map rename_term] in PHC.
  pose proof (push 2 (offset_bound P) G _ HS) as PHS;unfold raise in PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (push 2 (offset_bound P) G _ HV) as PHV;unfold raise in PHV. rewrite fact_rename in PHV;cbn [map rename_term] in PHV.
  pose proof (push 2 (offset_bound P) G _ HY) as PHY;unfold raise in PHY. rewrite fact_rename in PHY;cbn [map rename_term] in PHY.
  pose proof (push 2 (offset_bound P) G _ IP) as PIP;unfold raise in PIP. rewrite ArithmeticOffsetShiftNodeView.point_rename,binary_rename in PIP.
  pose proof (push 2 (offset_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite binary_rename in PHW.
  unfold ArithmeticOffsetShiftNodeView.result in HLam;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HLam].
  unfold raise;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
  eapply (ArithmeticWeakOffsetBetaValues.values_complete _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHL|apply under;exact PHD|apply under;exact PHE|apply under;exact PHA|apply under;exact PHB|apply under;exact PHC|apply under;exact PHS|apply under;exact PHV|apply under;exact PHY|apply under;exact PIP|apply here|apply under;exact PHW].
Defined.
Definition beta_complete G P n k e ann body arg da du v a b
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HL:derives G (Le e (src_bound P)))
  (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [da]))
  (HE:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [du]))
  (HA:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;ann]))
  (HB:derives G (fact (src_original P) (Succ (src_bound P)) Scope [Succ n;body]))
  (HC:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;arg]))
  (HS:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;arg;body;v]))
  (HV:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;v]))
  (HY:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;e;v;b]))
  (HX:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;e;binary TApp (binary TLam ann body) arg;a]))
  (HW:derives G (Le (query WeakTarget [Add n e;a;binary SContract da du;b]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [Add n e;a;binary SContract da du;b]).
Proof.
  pose proof (ArithmeticOffsetShiftNodeView.node_view G AppNode (offset_bound P) (offset_syntax P) (Succ (offset_bound P)) (offset_table P) k e (binary TLam ann body) arg a (offset_model G P HM) HX) as HI.
  pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
  pose proof (push 2 (offset_bound P) G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 (offset_bound P) G _ HL) as PHL;unfold raise in PHL.
  pose proof (push 2 (offset_bound P) G _ HD) as PHD;unfold raise in PHD. rewrite fact_rename in PHD;cbn [map rename_term] in PHD.
  pose proof (push 2 (offset_bound P) G _ HE) as PHE;unfold raise in PHE. rewrite fact_rename in PHE;cbn [map rename_term] in PHE.
  pose proof (push 2 (offset_bound P) G _ HA) as PHA;unfold raise in PHA. rewrite fact_rename in PHA;cbn [map rename_term] in PHA.
  pose proof (push 2 (offset_bound P) G _ HB) as PHB;unfold raise in PHB. rewrite fact_rename in PHB;cbn [map rename_term] in PHB.
  pose proof (push 2 (offset_bound P) G _ HC) as PHC;unfold raise in PHC. rewrite fact_rename in PHC;cbn [map rename_term] in PHC.
  pose proof (push 2 (offset_bound P) G _ HS) as PHS;unfold raise in PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (push 2 (offset_bound P) G _ HV) as PHV;unfold raise in PHV. rewrite fact_rename in PHV;cbn [map rename_term] in PHV.
  pose proof (push 2 (offset_bound P) G _ HY) as PHY;unfold raise in PHY. rewrite fact_rename in PHY;cbn [map rename_term] in PHY.
  pose proof (push 2 (offset_bound P) G _ HX) as PHX;unfold raise in PHX. rewrite fact_rename in PHX;cbn [map rename_term] in PHX. rewrite !binary_rename in PHX.
  pose proof (push 2 (offset_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite binary_rename in PHW.
  unfold ArithmeticOffsetShiftNodeView.result in HI;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HI].
  unfold raise;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
  eapply (with_application _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHL|apply under;exact PHD|apply under;exact PHE|apply under;exact PHA|apply under;exact PHB|apply under;exact PHC|apply under;exact PHS|apply under;exact PHV|apply under;exact PHY|apply here|apply under;exact PHW].
Defined.

End ArithmeticWeakOffsetBeta.
