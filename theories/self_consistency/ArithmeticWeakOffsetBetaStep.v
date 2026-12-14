(** Discharge the literal original weak beta rule under a bounded offset, retaining the exact rule descriptor and annotated input fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier ArithmeticWeakOffsetBeta ArithmeticNormalizedProgram ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticStructuralCallBounds.
Module ArithmeticWeakOffsetBetaStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakOffsetSetup.ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax.ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier.ArithmeticWeakOffsetCarrier ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition beta_step G P n k e t d u a b
 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HV:derives G (Le e (src_bound P)))
 (HA:derives G (shifted P k e t a)) (HB:derives G (shifted P k e u b))
 (HW:derives G (Le (query WeakTarget [Add n e;a;d;b]) (out_aux_bound P))) :
 branch target_beta G (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
 (query WeakTarget [n;t;d;u]) (output P (Add n e) a d b).
Proof.
 pose proof (push 7 (src_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
 pose proof (push 7 (src_bound P) G _ HK) as PHK;unfold raise in PHK.
 pose proof (push 7 (src_bound P) G _ HV) as PHV;unfold raise in PHV. cbn [rename_formula] in PHV.
 pose proof (push 7 (src_bound P) G _ HA) as PHA;unfold raise in PHA. rewrite shifted_rename in PHA.
 pose proof (push 7 (src_bound P) G _ HB) as PHB;unfold raise in PHB. rewrite shifted_rename in PHB.
 pose proof (push 7 (src_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW.
 unfold branch,raise;rewrite output_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 2 eq_refl (here _ _)) as HC;
    pose proof (argument C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;u]) 0 (slot NShape) [Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HD;
    pose proof (recursive_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;u]) 1 (slot NShape) [Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HE;
    pose proof (external_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;u]) 0 Scope [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HSa;
    pose proof (external_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;u]) 1 Scope [Succ (Var 0);Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HSb;
    pose proof (external_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;u]) 2 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HSu;
    pose proof (external_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;u]) 3 Substitute [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as Hsub;
    pose proof (external_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;u]) 4 Scope [Var 0;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HSv
  end.
 cbn [nth] in Hscope,HI,HC,HO.
 eapply (transport _ _ _ _ [Add (up 7 n) (up 7 e);up 7 a;binary SContract (Var 4) (Var 5);up 7 b]).
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]].
 - eapply (ArithmeticWeakOffsetBeta.beta_complete _ (up_parameters 7 P)).
   + apply under;exact PHM.
   + apply under;exact PHK.
   + apply under;exact PHV.
   + exact HD.
   + exact HE.
   + eapply transport;[|exact HSa]. split;[exact Hscope|split;[apply eq_reflexivity|exact tt]].
   + eapply transport;[|exact HSb]. split;[apply successor;exact Hscope|split;[apply eq_reflexivity|exact tt]].
   + eapply transport;[|exact HSu]. split;[exact Hscope|split;[apply eq_reflexivity|exact tt]].
   + exact Hsub.
   + eapply transport;[|exact HSv]. split;[exact Hscope|split;[apply eq_reflexivity|exact tt]].
   + eapply transport;[|apply under;exact PHB].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HO|split;[apply eq_reflexivity|exact tt]]]].
   + eapply transport;[|apply under;exact PHA].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
   + eapply left_equality;[apply symmetry;apply call_equal|apply under;exact PHW].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]].
Defined.


End ArithmeticWeakOffsetBetaStep.
