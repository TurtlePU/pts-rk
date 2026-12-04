(** Fixed actual models for agreement of raw replacement with ORIGINAL single substitution. No agreement or operation law is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticEnvironmentInsertionProgram ArithmeticInsertionShiftSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticElementaryIdentityExport ArithmeticVariableListBounds ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSetup ArithmeticModelCarrier ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupTotalSyntax ArithmeticVariableLookup ArithmeticEnvironmentLookupFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleOperations.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSyntax ArithmeticRawSingleLeaves ArithmeticRawSingleNodes ArithmeticRawReplacementFunctionLeaves ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseArguments ArithmeticSubstitutionBinaryConstructors.
Module ArithmeticRawSingleSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticWitnessAssignments.ArithmeticWitnessAssignments.
Import ArithmeticRawSingleSetup.ArithmeticRawSingleSetup.
Import ArithmeticRawSingleOperations.ArithmeticRawSingleOperations.
Import ArithmeticRawSingleSyntax.ArithmeticRawSingleSyntax ArithmeticHornCases.ArithmeticHornCases ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseArguments.ArithmeticClauseArguments.
Definition sort_step G P t n k I E u v x
 (HM:derives G (conditions P))
 (HP:derives G (before (property P) t))
 (HK:derives G (Le k n))
 (HI:derives G (identity P n I))
 (HC:derives G (scoped P n I))
 (HE:derives G (inserted P k I E))
 (HG:derives G (lookup P E k u))
 (HS:derives G (input P Scope [Succ n;t]))
 (HD:derives G (input P Substitute [k;u;t;v]))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;t;x])) :
 branch subst_sort G (input_bound P) (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) (Eq x v).
Proof.
 pose proof (push 4 (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map] in PHM.
 pose proof (push 4 (input_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [map] in PHP.
 pose proof (push 4 (input_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map] in PHK.
 pose proof (push 4 (input_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite identity_rename in PHI;cbn [map] in PHI.
 pose proof (push 4 (input_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite scoped_rename in PHC;cbn [map] in PHC.
 pose proof (push 4 (input_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite inserted_rename in PHE;cbn [map] in PHE.
 pose proof (push 4 (input_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite lookup_rename in PHG;cbn [map] in PHG.
 pose proof (push 4 (input_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite input_rename in PHS;cbn [map] in PHS.
 pose proof (push 4 (input_bound P) G _ HD) as PHD;unfold raise in PHD;rewrite input_rename in PHD;cbn [map] in PHD.
 pose proof (push 4 (input_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite raw_rename in PHR;cbn [map] in PHR.
 unfold branch;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C subst_sort (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [k;u;t;v] 0 eq_refl (here _ _)) as EK;
 pose proof (argument C subst_sort (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [k;u;t;v] 1 eq_refl (here _ _)) as EU;
 pose proof (argument C subst_sort (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [k;u;t;v] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C subst_sort (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [k;u;t;v] 3 eq_refl (here _ _)) as EV end.
 cbn [local_count nth] in EK,EU,ET,EV.
 eapply transitivity;[|exact EV].
 apply symmetry;eapply ArithmeticRawReplacementFunctionLeaves.sort_value;[eapply raw_model;relax PHM|].
eapply transport;[|relax PHR];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition below_step G P t n k I E u v x
 (HM:derives G (conditions P))
 (HP:derives G (before (property P) t))
 (HK:derives G (Le k n))
 (HI:derives G (identity P n I))
 (HC:derives G (scoped P n I))
 (HE:derives G (inserted P k I E))
 (HG:derives G (lookup P E k u))
 (HS:derives G (input P Scope [Succ n;t]))
 (HD:derives G (input P Substitute [k;u;t;v]))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;t;x])) :
 branch subst_below G (input_bound P) (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) (Eq x v).
Proof.
 pose proof (push 4 (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map] in PHM.
 pose proof (push 4 (input_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [map] in PHP.
 pose proof (push 4 (input_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map] in PHK.
 pose proof (push 4 (input_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite identity_rename in PHI;cbn [map] in PHI.
 pose proof (push 4 (input_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite scoped_rename in PHC;cbn [map] in PHC.
 pose proof (push 4 (input_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite inserted_rename in PHE;cbn [map] in PHE.
 pose proof (push 4 (input_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite lookup_rename in PHG;cbn [map] in PHG.
 pose proof (push 4 (input_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite input_rename in PHS;cbn [map] in PHS.
 pose proof (push 4 (input_bound P) G _ HD) as PHD;unfold raise in PHD;rewrite input_rename in PHD;cbn [map] in PHD.
 pose proof (push 4 (input_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite raw_rename in PHR;cbn [map] in PHR.
 unfold branch;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C subst_below (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 2)] [k;u;t;v] 0 eq_refl (here _ _)) as EK;
 pose proof (argument C subst_below (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 2)] [k;u;t;v] 1 eq_refl (here _ _)) as EU;
 pose proof (argument C subst_below (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 2)] [k;u;t;v] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C subst_below (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 2)] [k;u;t;v] 3 eq_refl (here _ _)) as EV end.
 cbn [local_count nth] in EK,EU,ET,EV.
 match goal with |-derives ?C _=>pose proof (premise C subst_below (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) 1 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HN end.
 eapply transitivity;[|exact EV].
 eapply ArithmeticRawSingleLeaves.below;[relax PHM|relax PHI|relax PHC|relax PHE|relax PHK|exact HN| |].
 - eapply right_equality;[exact EK|exact (and_left _ _ _ (tests _ subst_below (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) (here _ _)))].
 - eapply transport;[|relax PHR];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition selected_step G P t n k I E u v x
 (HM:derives G (conditions P))
 (HP:derives G (before (property P) t))
 (HK:derives G (Le k n))
 (HI:derives G (identity P n I))
 (HC:derives G (scoped P n I))
 (HE:derives G (inserted P k I E))
 (HG:derives G (lookup P E k u))
 (HS:derives G (input P Scope [Succ n;t]))
 (HD:derives G (input P Substitute [k;u;t;v]))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;t;x])) :
 branch subst_selected G (input_bound P) (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) (Eq x v).
Proof.
 pose proof (push 3 (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map] in PHM.
 pose proof (push 3 (input_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [map] in PHP.
 pose proof (push 3 (input_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map] in PHK.
 pose proof (push 3 (input_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite identity_rename in PHI;cbn [map] in PHI.
 pose proof (push 3 (input_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite scoped_rename in PHC;cbn [map] in PHC.
 pose proof (push 3 (input_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite inserted_rename in PHE;cbn [map] in PHE.
 pose proof (push 3 (input_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite lookup_rename in PHG;cbn [map] in PHG.
 pose proof (push 3 (input_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite input_rename in PHS;cbn [map] in PHS.
 pose proof (push 3 (input_bound P) G _ HD) as PHD;unfold raise in PHD;rewrite input_rename in PHD;cbn [map] in PHD.
 pose proof (push 3 (input_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite raw_rename in PHR;cbn [map] in PHR.
 unfold branch;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C subst_selected (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);Var 1] [k;u;t;v] 0 eq_refl (here _ _)) as EK;
 pose proof (argument C subst_selected (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);Var 1] [k;u;t;v] 1 eq_refl (here _ _)) as EU;
 pose proof (argument C subst_selected (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);Var 1] [k;u;t;v] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C subst_selected (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);Var 1] [k;u;t;v] 3 eq_refl (here _ _)) as EV end.
 cbn [local_count nth] in EK,EU,ET,EV.
 match goal with |-derives ?C _=>pose proof (premise C subst_selected (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) 1 Natural [Var 2;Var 0] ltac:(cbn;lia) eq_refl (here _ _)) as HN end.
 eapply transitivity;[|exact EV].
 eapply transitivity;[|apply symmetry;exact EU].
 eapply ArithmeticRawSingleLeaves.selected;[relax PHM| |relax PHG|].
 - eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[exact EK|exact tt]].
 - eapply transport;[|relax PHR];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition above_step G P t n k I E u v x
 (HM:derives G (conditions P))
 (HP:derives G (before (property P) t))
 (HK:derives G (Le k n))
 (HI:derives G (identity P n I))
 (HC:derives G (scoped P n I))
 (HE:derives G (inserted P k I E))
 (HG:derives G (lookup P E k u))
 (HS:derives G (input P Scope [Succ n;t]))
 (HD:derives G (input P Substitute [k;u;t;v]))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;t;x])) :
 branch subst_above G (input_bound P) (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) (Eq x v).
Proof.
 pose proof (push 5 (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map] in PHM.
 pose proof (push 5 (input_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [map] in PHP.
 pose proof (push 5 (input_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map] in PHK.
 pose proof (push 5 (input_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite identity_rename in PHI;cbn [map] in PHI.
 pose proof (push 5 (input_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite scoped_rename in PHC;cbn [map] in PHC.
 pose proof (push 5 (input_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite inserted_rename in PHE;cbn [map] in PHE.
 pose proof (push 5 (input_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite lookup_rename in PHG;cbn [map] in PHG.
 pose proof (push 5 (input_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite input_rename in PHS;cbn [map] in PHS.
 pose proof (push 5 (input_bound P) G _ HD) as PHD;unfold raise in PHD;rewrite input_rename in PHD;cbn [map] in PHD.
 pose proof (push 5 (input_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite raw_rename in PHR;cbn [map] in PHR.
 unfold branch;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C subst_above (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [k;u;t;v] 0 eq_refl (here _ _)) as EK;
 pose proof (argument C subst_above (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [k;u;t;v] 1 eq_refl (here _ _)) as EU;
 pose proof (argument C subst_above (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [k;u;t;v] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C subst_above (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [k;u;t;v] 3 eq_refl (here _ _)) as EV end.
 cbn [local_count nth] in EK,EU,ET,EV.
 match goal with |-derives ?C _=>pose proof (premise C subst_above (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) 1 Natural [Var 2;Succ (Var 4)] ltac:(cbn;lia) eq_refl (here _ _)) as HN end.
 match goal with |-derives ?C _=>pose proof (premise C subst_above (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) 2 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HB end.
 eapply transitivity;[|exact EV].
 eapply ArithmeticRawSingleLeaves.above;[relax PHM|relax PHI|relax PHC|relax PHE|relax PHK|exact HN|exact HB| | |].
 - eapply left_equality;[exact EK|exact (and_left _ _ _ (tests _ subst_above (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) (here _ _)))].
 - eapply transport;[|relax PHS];split;[apply eq_reflexivity|split;[apply symmetry;exact ET|exact tt]].
 - eapply transport;[|relax PHR];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition node_step G q P t n k I E u v x
 (HM:derives G (conditions P))
 (HP:derives G (before (property P) t))
 (HK:derives G (Le k n))
 (HI:derives G (identity P n I))
 (HC:derives G (scoped P n I))
 (HE:derives G (inserted P k I E))
 (HG:derives G (lookup P E k u))
 (HS:derives G (input P Scope [Succ n;t]))
 (HD:derives G (input P Substitute [k;u;t;v]))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;t;x])) :
 branch (ArithmeticSubstitutionBinaryConstructors.clause q) G (input_bound P) (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) (Eq x v).
Proof.
 set (l:=ArithmeticSubstitutionBinaryConstructors.size q).
 pose proof (push l (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map] in PHM.
 pose proof (push l (input_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [map] in PHP.
 pose proof (push l (input_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map] in PHK.
 pose proof (push l (input_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite identity_rename in PHI;cbn [map] in PHI.
 pose proof (push l (input_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite scoped_rename in PHC;cbn [map] in PHC.
 pose proof (push l (input_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite inserted_rename in PHE;cbn [map] in PHE.
 pose proof (push l (input_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite lookup_rename in PHG;cbn [map] in PHG.
 pose proof (push l (input_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite input_rename in PHS;cbn [map] in PHS.
 pose proof (push l (input_bound P) G _ HD) as PHD;unfold raise in PHD;rewrite input_rename in PHD;cbn [map] in PHD.
 pose proof (push l (input_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite raw_rename in PHR;cbn [map] in PHR.
 unfold branch;rewrite ArithmeticSubstitutionBinaryConstructors.local_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticSubstitutionBinaryConstructors.clause q) (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;u;t;v] 0 (ArithmeticSubstitutionBinaryConstructors.head_exact q) (here _ _)) as EK;
 pose proof (argument C (ArithmeticSubstitutionBinaryConstructors.clause q) (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;u;t;v] 1 (ArithmeticSubstitutionBinaryConstructors.head_exact q) (here _ _)) as EU;
 pose proof (argument C (ArithmeticSubstitutionBinaryConstructors.clause q) (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;u;t;v] 2 (ArithmeticSubstitutionBinaryConstructors.head_exact q) (here _ _)) as ET;
 pose proof (argument C (ArithmeticSubstitutionBinaryConstructors.clause q) (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;u;t;v] 3 (ArithmeticSubstitutionBinaryConstructors.head_exact q) (here _ _)) as EV end.
 rewrite ArithmeticSubstitutionBinaryConstructors.local_size in EK,EU,ET,EV;fold l in EK,EU,ET,EV;cbn [nth] in EK,EU,ET,EV.
 match goal with |-derives ?C _=>pose proof (ArithmeticSubstitutionBinaryConstructors.first_premise C q (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) (here _ _)) as HA end.
 match goal with |-derives ?C _=>pose proof (ArithmeticSubstitutionBinaryConstructors.second_premise C q (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) (here _ _)) as HB end.
 match goal with |-derives ?C _=>pose proof (ArithmeticSubstitutionBinaryConstructors.link_premise C q (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) (here _ _)) as HL end.
 rewrite ArithmeticSubstitutionBinaryConstructors.local_size in HA,HB,HL;fold l in HA,HB,HL.
 eapply transitivity;[|exact EV].
 eapply ArithmeticRawSingleNodes.node;[relax PHM| | |relax PHK|relax PHI|relax PHC|relax PHE|relax PHG| | | | |].
 - eapply prior_value;[relax PHP|eapply right_equality;[exact ET|apply first_bound]].
 - eapply prior_value;[relax PHP|eapply right_equality;[exact ET|apply second_bound]].
 - eapply transport;[|relax PHS];split;[apply eq_reflexivity|split;[apply symmetry;exact ET|exact tt]].
 - eapply transport;[|exact HA];split;[exact EK|split;[exact EU|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|exact HB];split;[apply ArithmeticBinaryConstructors.next_equal;exact EK|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticSubstitutionBinaryConstructors.link_equal;[exact EU|apply eq_reflexivity|exact HL].
 - eapply transport;[|relax PHR];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticRawSingleSteps.
