(** Fixed actual models for agreement of raw replacement with ORIGINAL single substitution. No agreement or operation law is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticEnvironmentInsertionProgram ArithmeticInsertionShiftSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticElementaryIdentityExport ArithmeticVariableListBounds ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSetup ArithmeticModelCarrier ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupTotalSyntax ArithmeticVariableLookup ArithmeticEnvironmentLookupFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleOperations.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSyntax ArithmeticRawSingleLift ArithmeticRawReplacementNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticScopeViews.
Module ArithmeticRawSingleNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticWitnessAssignments.ArithmeticWitnessAssignments.
Import ArithmeticRawSingleSetup.ArithmeticRawSingleSetup.
Import ArithmeticRawSingleOperations.ArithmeticRawSingleOperations.
Import ArithmeticRawSingleSyntax.ArithmeticRawSingleSyntax.
Definition binder_child G P n k I E F u w b y v
 (HM:derives G (conditions P)) (HP:derives G (at_code P b))
 (HK:derives G (Le k n)) (HI:derives G (identity P n I)) (HE:derives G (inserted P k I E))
 (HG:derives G (lookup P E k u)) (HS:derives G (input P Scope [Succ (Succ n);b]))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;F]))
 (HL:derives G (input P Shift [Zero;u;w])) (HD:derives G (input P Substitute [Succ k;w;b;v]))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ n;ArithmeticRawSingleLift.lifted F;b;y])) : derives G (Eq y v).
Proof.
 pose proof (ArithmeticRawSingleLift.selected_lift G P E F k u w HM
 (raw_field G P _ _ 0 HF) (input_field G P _ _ 0 HD) (input_field G P _ _ 1 HL)
 (raw_field G P _ _ 1 HR) HG HF HL) as NG.
 pose proof (ArithmeticRawSingleLift.next_identity G P n k I E F HM HI HE HF
 (input_field G P _ _ 0 HD) (raw_field G P _ _ 1 HR)
 (forget_successor _ _ _ (input_field G P _ _ 0 HS))) as EX.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;try rewrite ArithmeticRawSingleLift.lifted_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite at_rename in PHP;try rewrite ArithmeticRawSingleLift.lifted_rename in PHP.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;try rewrite ArithmeticRawSingleLift.lifted_rename in PHK.
 pose proof (renaming _ _ Datatypes.S NG) as PNG;rewrite lookup_rename in PNG;try rewrite ArithmeticRawSingleLift.lifted_rename in PNG.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite input_rename in PHS;try rewrite ArithmeticRawSingleLift.lifted_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;rewrite input_rename in PHD;try rewrite ArithmeticRawSingleLift.lifted_rename in PHD.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite raw_rename in PHR;try rewrite ArithmeticRawSingleLift.lifted_rename in PHR.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;cbn [rename_formula].
 eapply use_at;
 [relax PHM|relax PHP|apply successor_monotone;relax PHK|
  eapply and_left;eapply and_right;apply here|
  eapply and_left;eapply and_right;eapply and_right;apply here|
  eapply and_right;eapply and_right;eapply and_right;apply here|
  relax PNG|relax PHS|relax PHD|relax PHR].
Defined.
Definition node_values G q P n k I E u w a b va vb outx x y F
 (HM:derives G (conditions P)) (PA:derives G (at_code P a)) (PB:derives G (at_code P b))
 (HK:derives G (Le k n)) (HI:derives G (identity P n I)) (HC:derives G (scoped P n I))
 (HE:derives G (inserted P k I E)) (HG:derives G (lookup P E k u))
 (HS:derives G (input P Scope [Succ n;binary (tag q) a b]))
 (HA:derives G (input P Substitute [k;u;a;va]))
 (HB:derives G (input P Substitute [ArithmeticBinaryConstructors.next q k;w;b;vb]))
 (HL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (input_table P) (Succ (input_bound P)) u w))
 (HV:derives G (ArithmeticRawReplacementNodeView.point q (raw_table P) (Succ (raw_bound P)) n E a b outx x y F)) :
 derives G (Eq outx (binary (tag q) va vb)).
Proof.
 pose proof (ArithmeticScopeViews.node_children G q (input_bound P) (input_table P) (Succ n) a b (input_model G P HM) HS) as SC.
 pose proof (and_left _ _ _ SC) as SA.
 pose proof (and_right _ _ _ SC) as SB.
 pose proof (and_left _ _ _ HV) as EO.
 pose proof (and_left _ _ _ (and_right _ _ _ HV)) as RA.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HV))) as RF.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HV))) as RB.
 eapply transitivity;[exact EO|apply binary_equal].
 - exact (use_at G P a n k I E u va x HM PA HK HI HC HE HG SA HA RA).
 - destruct q;cbn [ArithmeticBinaryConstructors.next ArithmeticRawReplacementNodeView.link ArithmeticRawReplacementNodeView.environment ArithmeticSubstitutionBinaryConstructors.link] in *.
   + exact (binder_child G P n k I E F u w b y vb HM PB HK HI HE HG SB RF HL HB RB).
   + exact (binder_child G P n k I E F u w b y vb HM PB HK HI HE HG SB RF HL HB RB).
   + eapply use_at;[exact HM|exact PB|exact HK|exact HI|exact HC|exact HE|exact HG|exact SB| |exact RB].
     eapply transport;[|exact HB];split;[apply eq_reflexivity|split;[apply symmetry;exact HL|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition node G q P n k I E u w a b va vb x
 (HM:derives G (conditions P)) (PA:derives G (at_code P a)) (PB:derives G (at_code P b))
 (HK:derives G (Le k n)) (HI:derives G (identity P n I)) (HC:derives G (scoped P n I))
 (HE:derives G (inserted P k I E)) (HG:derives G (lookup P E k u))
 (HS:derives G (input P Scope [Succ n;binary (tag q) a b]))
 (HA:derives G (input P Substitute [k;u;a;va]))
 (HB:derives G (input P Substitute [ArithmeticBinaryConstructors.next q k;w;b;vb]))
 (HL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (input_table P) (Succ (input_bound P)) u w))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;binary (tag q) a b;x])) :
 derives G (Eq x (binary (tag q) va vb)).
Proof.
 pose proof (ArithmeticRawReplacementNodeView.node_view G q (raw_bound P) (input_table P) (Succ (input_bound P)) (raw_table P) n E a b x (raw_model G P HM) HR) as EX.
 pose proof (push 3 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map] in PHM;try rewrite binary_rename in PHM;try rewrite ArithmeticBinaryConstructors.next_rename in PHM.
 pose proof (push 3 (raw_bound P) G _ PA) as PPA;unfold raise in PPA;rewrite at_rename in PPA;cbn [map] in PPA;try rewrite binary_rename in PPA;try rewrite ArithmeticBinaryConstructors.next_rename in PPA.
 pose proof (push 3 (raw_bound P) G _ PB) as PPB;unfold raise in PPB;rewrite at_rename in PPB;cbn [map] in PPB;try rewrite binary_rename in PPB;try rewrite ArithmeticBinaryConstructors.next_rename in PPB.
 pose proof (push 3 (raw_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map] in PHK;try rewrite binary_rename in PHK;try rewrite ArithmeticBinaryConstructors.next_rename in PHK.
 pose proof (push 3 (raw_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite identity_rename in PHI;cbn [map] in PHI;try rewrite binary_rename in PHI;try rewrite ArithmeticBinaryConstructors.next_rename in PHI.
 pose proof (push 3 (raw_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite scoped_rename in PHC;cbn [map] in PHC;try rewrite binary_rename in PHC;try rewrite ArithmeticBinaryConstructors.next_rename in PHC.
 pose proof (push 3 (raw_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite inserted_rename in PHE;cbn [map] in PHE;try rewrite binary_rename in PHE;try rewrite ArithmeticBinaryConstructors.next_rename in PHE.
 pose proof (push 3 (raw_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite lookup_rename in PHG;cbn [map] in PHG;try rewrite binary_rename in PHG;try rewrite ArithmeticBinaryConstructors.next_rename in PHG.
 pose proof (push 3 (raw_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite input_rename in PHS;cbn [map] in PHS;try rewrite binary_rename in PHS;try rewrite ArithmeticBinaryConstructors.next_rename in PHS.
 pose proof (push 3 (raw_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite input_rename in PHA;cbn [map] in PHA;try rewrite binary_rename in PHA;try rewrite ArithmeticBinaryConstructors.next_rename in PHA.
 pose proof (push 3 (raw_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite input_rename in PHB;cbn [map] in PHB;try rewrite binary_rename in PHB;try rewrite ArithmeticBinaryConstructors.next_rename in PHB.
 pose proof (push 3 (raw_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite ArithmeticSubstitutionBinaryConstructors.link_rename in PHL;cbn [map] in PHL;try rewrite binary_rename in PHL;try rewrite ArithmeticBinaryConstructors.next_rename in PHL.
 unfold ArithmeticRawReplacementNodeView.result in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold raise;cbn [rename_formula];rewrite binary_rename.
 eapply node_values;[relax PHM|relax PPA|relax PPB|relax PHK|relax PHI|relax PHC|relax PHE|relax PHG|relax PHS|relax PHA|relax PHB|relax PHL|apply here].
Defined.
End ArithmeticRawSingleNodes.
Print Assumptions ArithmeticRawSingleNodes.node.
