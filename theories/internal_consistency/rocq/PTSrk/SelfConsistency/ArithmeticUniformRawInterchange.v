(** Raw substitution interchange from actual input models and operations.
    Construct the original, environment, iterated and totality helper models;
    return literal Substitute in the supplied fixed original destination. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetNodesSyntax
 ArithmeticTermNodesProgram ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticReadbackStepReserve
 ArithmeticRecoveredReadbackStep ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackFunctionSyntax ArithmeticTermNodesRecovery ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetModelRecovery ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySetup ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticTermNodesBounds ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySyntax ArithmeticRawExponentBudget
 ArithmeticAdditionOrder ArithmeticReadbackCountReserve ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesBounds ArithmeticNumericEnvelopes
 ArithmeticNumericSlack ArithmeticShiftNodesSyntax ArithmeticReadbackRecoverySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryBounds ArithmeticReadbackModelRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryInitial ArithmeticTermNodesTotality
 ArithmeticTermNodesSyntax ArithmeticModelTelescope ArithmeticRelativeModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticConstructedRawWeak ArithmeticRawWeakModelSyntax
 ArithmeticRawWeakSyntax ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax
 ArithmeticRawReplacementProgram ArithmeticRawInterchangeModelSyntax ArithmeticRawWeakSetup.
From PTSrk.SelfConsistency Require Import ArithmeticRecoveredRawWeak ArithmeticRawReplacementCarrier
 ArithmeticHereditaryCarrier ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentModels
 ArithmeticIteratedEnvironmentModelSyntax ArithmeticIteratedEnvironmentSyntax ArithmeticOffsetEnvironmentSetup
 ArithmeticRawReplacementTotalModels ArithmeticRawReplacementTotalModelSyntax ArithmeticCountedModelSyntax
 ArithmeticOriginalModelExistence ArithmeticNormalizedModelExistence ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticUniformRawWeakSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticRawInterchangeFixed ArithmeticRawInterchangeSyntax ArithmeticModelCarrier.
Module ArithmeticUniformRawInterchange.

Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticReadbackRecoverySetup.ArithmeticReadbackRecoverySetup
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticReadbackRecoverySyntax.ArithmeticReadbackRecoverySyntax.
Import ArithmeticReadbackRecoveryBounds.ArithmeticReadbackRecoveryBounds.
Import ArithmeticUniformRawWeakSyntax.ArithmeticUniformRawWeakSyntax.
Import ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax.
(** A,R,H,F,Y,J,W,V,n,k,E,D,u,t,s,x,a,b. *)
Definition base (f:nat->term):=Add (f 0) (Add (f 4) (invoke Scope [f 0;f 0])).
Lemma base_rename f rho : rename_term rho (base f)=base (fun i=>rename_term rho (f i)).
Proof. unfold base;cbn [rename_term];rewrite invoke_rename;reflexivity. Qed.
Definition base_original G f : derives G (Le (f 0) (base f)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition base_raw G f : derives G (Le (f 4) (base f)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition base_scope G f : derives G (Le (invoke Scope [f 0;f 0]) (base f)).
Proof. eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition basis f P F (g:nat->term):=ArithmeticIteratedEnvironmentBounds.instance (base f) (f 2) P F
 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7).
Lemma basis_rename f P F g rho : ArithmeticIteratedEnvironmentSetup.rename_parameters rho (basis f P F g)=
 basis (fun i=>rename_term rho (f i)) (rename_term rho P) (rename_term rho F) (fun i=>rename_term rho (g i)).
Proof. unfold basis;rewrite ArithmeticIteratedEnvironmentBounds.instance_rename,base_rename;reflexivity. Qed.
Definition whole f P F g (h:nat->term):=ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters (basis f P F g) (h 0) (h 1) (h 2).
Lemma whole_rename f P F g h rho : ArithmeticRawReplacementTotalSetup.rename_parameters rho (whole f P F g h)=
 whole (fun i=>rename_term rho (f i)) (rename_term rho P) (rename_term rho F) (fun i=>rename_term rho (g i)) (fun i=>rename_term rho (h i)).
Proof.
 unfold whole.
 change (ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters
 (ArithmeticIteratedEnvironmentSetup.rename_parameters rho (basis f P F g))
 (rename_term rho (h 0)) (rename_term rho (h 1)) (rename_term rho (h 2)) =
 ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters
 (basis (fun i=>rename_term rho (f i)) (rename_term rho P) (rename_term rho F) (fun i=>rename_term rho (g i)))
 (rename_term rho (h 0)) (rename_term rho (h 1)) (rename_term rho (h 2))).
 rewrite basis_rename;reflexivity. Qed.
Definition limit f:=ArithmeticRawInterchangeModelSyntax.completion_size (whole f Zero Zero (fun _=>Zero) (fun _=>Zero)).
Lemma limit_rename f rho : rename_term rho (limit f)=limit (fun i=>rename_term rho (f i)).
Proof. unfold limit;rewrite ArithmeticRawInterchangeModelSyntax.completion_size_rename,whole_rename;reflexivity. Qed.
Definition inputs (f:nat->term):=And (model (f 0) (f 1) (Succ (f 0))) (And (ArithmeticHereditaryFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2))) (And (ArithmeticRawReplacementProgram.model (f 4) (f 1) (Succ (f 0)) (f 5) (Succ (f 4))) (And (ArithmeticHereditaryFacts.fact (f 3) (Succ (f 2)) ArithmeticHereditaryProgram.EnvScope [f 8;f 9;f 10]) (And (fact (f 1) (Succ (f 0)) Scope [f 9;f 12]) (And (fact (f 1) (Succ (f 0)) Scope [Succ (f 9);f 13]) (And (fact (f 1) (Succ (f 0)) Substitute [Zero;f 12;f 13;f 14]) (And (ArithmeticRawReplacementProgram.fact (f 5) (Succ (f 4)) ArithmeticRawReplacementProgram.Map [f 10;f 11]) (And (ArithmeticRawReplacementProgram.fact (f 5) (Succ (f 4)) ArithmeticRawReplacementProgram.Replace [f 8;f 10;f 14;f 15]) (And (ArithmeticRawReplacementProgram.fact (f 5) (Succ (f 4)) ArithmeticRawReplacementProgram.Replace [Succ (f 8);lifted (f 11);f 13;f 16]) (And (ArithmeticRawReplacementProgram.fact (f 5) (Succ (f 4)) ArithmeticRawReplacementProgram.Replace [f 8;f 10;f 12;f 17]) (And (model (f 6) (f 7) (Succ (f 6))) (Le (limit f) (f 6))))))))))))).
Lemma inputs_rename f rho : rename_formula rho (inputs f)=inputs (fun i=>rename_term rho (f i)).
Proof. unfold inputs;cbn [rename_formula];rewrite !model_rename,ArithmeticHereditaryFacts.model_rename,
 ArithmeticRawReplacementProgram.model_rename,ArithmeticHereditaryFacts.fact_rename,!fact_rename,
 !ArithmeticRawReplacementProgram.fact_rename;cbn [map rename_term];rewrite lifted_rename,limit_rename;reflexivity. Qed.
Definition output (f:nat->term):=fact (f 7) (Succ (f 6)) Substitute [Zero;f 17;f 16;f 15].
Lemma output_rename f rho : rename_formula rho (output f)=output (fun i=>rename_term rho (f i)).
Proof. unfold output;rewrite fact_rename;reflexivity. Qed.
Definition source_original G f (HI:derives G (inputs f)) : derives G (model (f 0) (f 1) (Succ (f 0))).
Proof. do 0 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_environment G f (HI:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2))).
Proof. do 1 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_raw G f (HI:derives G (inputs f)) : derives G (ArithmeticRawReplacementProgram.model (f 4) (f 1) (Succ (f 0)) (f 5) (Succ (f 4))).
Proof. do 2 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_scope G f (HI:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.fact (f 3) (Succ (f 2)) ArithmeticHereditaryProgram.EnvScope [f 8;f 9;f 10]).
Proof. do 3 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition argument_scope G f (HI:derives G (inputs f)) : derives G (fact (f 1) (Succ (f 0)) Scope [f 9;f 12]).
Proof. do 4 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition body_scope G f (HI:derives G (inputs f)) : derives G (fact (f 1) (Succ (f 0)) Scope [Succ (f 9);f 13]).
Proof. do 5 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_substitution G f (HI:derives G (inputs f)) : derives G (fact (f 1) (Succ (f 0)) Substitute [Zero;f 12;f 13;f 14]).
Proof. do 6 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_shift G f (HI:derives G (inputs f)) : derives G (ArithmeticRawReplacementProgram.fact (f 5) (Succ (f 4)) ArithmeticRawReplacementProgram.Map [f 10;f 11]).
Proof. do 7 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replace_contractum G f (HI:derives G (inputs f)) : derives G (ArithmeticRawReplacementProgram.fact (f 5) (Succ (f 4)) ArithmeticRawReplacementProgram.Replace [f 8;f 10;f 14;f 15]).
Proof. do 8 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replace_body G f (HI:derives G (inputs f)) : derives G (ArithmeticRawReplacementProgram.fact (f 5) (Succ (f 4)) ArithmeticRawReplacementProgram.Replace [Succ (f 8);lifted (f 11);f 13;f 16]).
Proof. do 9 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replace_argument G f (HI:derives G (inputs f)) : derives G (ArithmeticRawReplacementProgram.fact (f 5) (Succ (f 4)) ArithmeticRawReplacementProgram.Replace [f 8;f 10;f 12;f 17]).
Proof. do 10 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition target_model G f (HI:derives G (inputs f)) : derives G (model (f 6) (f 7) (Succ (f 6))).
Proof. do 11 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition target_capacity G f (HI:derives G (inputs f)) : derives G (Le (limit f) (f 6)).
Proof. do 12 apply and_right in HI;exact HI. Defined.
Definition with_total G f P F g h
 (HI:derives G (inputs f))
 (MT:derives G (ArithmeticRawReplacementTotalSetup.conditions (whole f P F g h))) : derives G (output f).
Proof.
 pose proof (source_original G f HI) as MR.
 pose proof (ArithmeticRawReplacementTotalSetup.source_model G _ MT) as MC.
 pose proof (ArithmeticRawReplacementTotalSetup.output_model G _ MT) as MO.
 pose proof (ArithmeticRawReplacementTotalSetup.raw_model G _ MT) as MD.
 pose proof (ArithmeticRawReplacementTotalSetup.environment_conditions G _ MT) as ME.
 pose proof (ArithmeticOffsetEnvironmentSetup.source_model G _ (ArithmeticIteratedEnvironmentSetup.offset_conditions G _ ME)) as MF.
 assert (BO:derives G (Le (f 0) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h)))).
 { eapply transitive;[apply base_original|exact (ArithmeticRawReplacementTotalSetup.source_cover G (whole f P F g h))]. }
 assert (BY:derives G (Le (f 4) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h)))).
 { eapply transitive;[apply base_raw|exact (ArithmeticRawReplacementTotalSetup.source_cover G (whole f P F g h))]. }
 pose proof (ArithmeticHereditaryCarrier.two_model_fact G (f 2) (f 2) (f 0) (base f) (f 1) P (f 3) F ArithmeticHereditaryProgram.EnvScope
  [f 8;f 9;f 10] (reflexive G (f 2)) (base_original G f) MR MC (source_environment G f HI) MF (environment_scope G f HI)) as HE.
 pose proof (ArithmeticModelCarrier.original_fact G (f 0) (base f) (f 1) P Scope [f 9;f 12]
  (base_original G f) MR MC (argument_scope G f HI)) as HU.
 pose proof (ArithmeticRawReplacementCarrier.two_model_fact G (f 4) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h))
 (f 0) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h)) (f 1) (h 1) (f 5) (h 2) ArithmeticRawReplacementProgram.Map
 [f 10;f 11] BY BO MR MO (source_raw G f HI) MD (environment_shift G f HI)) as HS.
 pose proof (ArithmeticRawReplacementCarrier.two_model_fact G (f 4) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h))
 (f 0) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h)) (f 1) (h 1) (f 5) (h 2) ArithmeticRawReplacementProgram.Replace
 [f 8;f 10;f 14;f 15] BY BO MR MO (source_raw G f HI) MD (replace_contractum G f HI)) as HC.
 pose proof (ArithmeticRawReplacementCarrier.two_model_fact G (f 4) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h))
 (f 0) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h)) (f 1) (h 1) (f 5) (h 2) ArithmeticRawReplacementProgram.Replace
 [Succ (f 8);lifted (f 11);f 13;f 16] BY BO MR MO (source_raw G f HI) MD (replace_body G f HI)) as HB.
 pose proof (ArithmeticRawReplacementCarrier.two_model_fact G (f 4) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h))
 (f 0) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h)) (f 1) (h 1) (f 5) (h 2) ArithmeticRawReplacementProgram.Replace
 [f 8;f 10;f 12;f 17] BY BO MR MO (source_raw G f HI) MD (replace_argument G f HI)) as HA.
 apply (ArithmeticRawInterchangeFixed.construct G (whole f P F g h) (f 0) (f 1) (f 6) (f 7)
  (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) (f 16) (f 17)).
 apply and_intro;[exact MT|apply and_intro;[exact MR|]].
 apply and_intro;[apply base_original|apply and_intro;[apply base_scope|]].
 apply and_intro;[exact HE|apply and_intro;[exact HU|]].
 apply and_intro;[exact (body_scope G f HI)|apply and_intro;[exact (source_substitution G f HI)|]].
 apply and_intro;[exact HS|apply and_intro;[exact HC|]].
 apply and_intro;[exact HB|apply and_intro;[exact HA|]].
 apply and_intro;[exact (target_model G f HI)|exact (target_capacity G f HI)].
Defined.
Definition with_iterated G f P F g
 (HI:derives G (inputs f))
 (ME:derives G (ArithmeticIteratedEnvironmentSetup.conditions (basis f P F g))) : derives G (output f).
Proof.
 pose proof (push 3 (ArithmeticRawReplacementTotalModelSyntax.cap (basis f P F g)) G _ HI) as PI;
 unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticRawReplacementTotalModels.construct G (basis f P F g) ME) as EX.
 unfold ArithmeticRawReplacementTotalModelSyntax.package in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold raise;rewrite output_rename.
 eapply (with_total _ (fun i=>up 3 (f i)) (up 3 P) (up 3 F) (fun i=>up 3 (g i)) (fun i=>Var (2-i)));
 [relax PI|].
 unfold whole,up;rewrite <- (basis_rename f P F g (fun i=>3+i));apply here.
Defined.
Definition with_base G f P F (HI:derives G (inputs f))
 (MP:derives G (model (base f) P (Succ (base f))))
 (MF:derives G (ArithmeticHereditaryFacts.model (f 2) P (Succ (base f)) F (Succ (f 2)))) : derives G (output f).
Proof.
 pose (C:=ArithmeticFiniteSetActions.capacity (Succ (ArithmeticIteratedEnvironmentBounds.target_limit (base f) (f 2)))).
 pose proof (push 8 C G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticIteratedEnvironmentModels.construct G (base f) (f 2) P F MP MF) as EX.
 unfold ArithmeticIteratedEnvironmentModelSyntax.package in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold raise;rewrite output_rename.
 eapply (with_iterated _ (fun i=>up 8 (f i)) (up 8 P) (up 8 F) (fun i=>Var (7-i)));
 [relax PI|].
 unfold basis,up;rewrite <- (base_rename f (fun i=>8+i));apply here.
Defined.
Definition after_base G f P (HI:derives G (inputs f))
 (MP:derives G (model (base f) P (Succ (base f)))) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MP) as PP;rewrite model_rename in PP;cbn [rename_term] in PP;rewrite base_rename in PP.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (f 2) P (Succ (base f)) (Succ (f 2)))|].
 unfold shift_formula;rewrite output_rename.
 eapply (with_base _ (fun i=>shift_term (f i)) (shift_term P) (Var 0));
 [apply under;exact PI|apply under;exact PP|eapply and_right;apply here].
Defined.
Definition construct G f (HI:derives G (inputs f)) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (base f) (Succ (base f)))|].
 unfold shift_formula;rewrite output_rename.
 eapply (after_base _ (fun i=>shift_term (f i)) (Var 0));[apply under;exact PI|eapply and_right;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 18
 (Imp (inputs (fun i=>Var (17-i))) (output (fun i=>Var (17-i)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 18 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticUniformRawInterchange.
Print Assumptions ArithmeticUniformRawInterchange.construct.
Print Assumptions ArithmeticUniformRawInterchange.universal.
