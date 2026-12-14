(** Recover a bounded actual ReadN witness from the fixed history fold. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryCapacity ArithmeticStandardBounds ArithmeticTermTowerBounds ArithmeticAffineIterationEnvelope ArithmeticAdditionOrder ArithmeticSuccessorDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryBudget ArithmeticNormalizedFacts ArithmeticNormalStepProgram ArithmeticStandardChainSyntax ArithmeticStandardBoundedPrefix ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticRawSubstitutionModelSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistorySyntax ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticNormalizedProgram ArithmeticNormalHistoryTraversal ArithmeticConstructedNormalStepInput ArithmeticDomainDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryModels ArithmeticConstructedNormalStep ArithmeticConstructedContractSyntax ArithmeticStandardExtensionBounds ArithmeticCountedModelBounds ArithmeticTermNodesCodeBound ArithmeticModelTelescope ArithmeticStandardExtensionBudget ArithmeticProductComparison ArithmeticForwardWorkEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryStep ArithmeticFixedForwardInvariant ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryFold ArithmeticStandardIdentity.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryInitial ArithmeticFixedStandardReadback ArithmeticStandardReadbackBudget ArithmeticUniformStandardBound ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticClauseAssignments.
Module ArithmeticFixedHistoryReadback.
Import ArithmeticClauseAssignments.ArithmeticClauseAssignments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.

Import ArithmeticFixedHistoryBudget.ArithmeticFixedHistoryBudget ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Import ArithmeticFixedHistorySyntax.ArithmeticFixedHistorySyntax ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Import ArithmeticFixedHistoryModels.ArithmeticFixedHistoryModels ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Definition bound f:=ArithmeticTermTowerBounds.iterate ArithmeticFixedStandardReadback.fixed_height (fields f).
Lemma bound_rename f rho : rename_term rho (bound f)=bound (fun z=>rename_term rho (f z)).
Proof. unfold bound;rewrite ArithmeticTermTowerBounds.iterate_rename,fields_rename;reflexivity. Qed.
Definition destination f W U Z Q:=And (model W U (Succ W))
 (And (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)) (And (Le (bound f) W) (Le (bound f) Z))).
Lemma destination_rename f W U Z Q rho : rename_formula rho (destination f W U Z Q)=destination (fun z=>rename_term rho (f z)) (rename_term rho W) (rename_term rho U) (rename_term rho Z) (rename_term rho Q).
Proof. unfold destination;cbn [rename_formula];rewrite (model_rename W U (Succ W) rho), (ArithmeticNormalizedFacts.model_rename Z U (Succ W) Q (Succ Z) rho);cbn [rename_term];rewrite !bound_rename;reflexivity. Qed.
Definition result (f:nat->term) (W U:term) Z Q:=exists_block 1 (bound f)
 (ArithmeticNormalizedFacts.fact (up 1 Q) (Succ (up 1 Z)) ArithmeticNormalizedProgram.ReadN [up 1 (f 12);up 1 (f 13);Var 0;up 1 (f 14)]).
Lemma result_rename f W U Z Q rho : rename_formula rho (result f W U Z Q)=result (fun z=>rename_term rho (f z)) (rename_term rho W) (rename_term rho U) (rename_term rho Z) (rename_term rho Q).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,bound_rename,ArithmeticNormalizedFacts.fact_rename;cbn [map rename_term];rewrite !up_rename;reflexivity. Qed.
Definition introduce G f W U Z Q d (BD:derives G (Le d (bound f)))
 (HF:derives G (ArithmeticNormalizedFacts.fact Q (Succ Z) ArithmeticNormalizedProgram.ReadN [f 12;f 13;d;f 14])) : derives G (result f W U Z Q).
Proof. unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>d));[intros k HK;exact BD|].
 unfold ArithmeticNormalizedFacts.fact;rewrite fact_subst;cbn [map subst_term];rewrite !assign_up;exact HF. Defined.
Definition from_readback G f d W U Z Q
 (HC:derives G (Le (ArithmeticFixedStandardReadback.limit (f 12) (f 13) d) (bound f)))
 (HR:derives G (ArithmeticFixedStandardReadback.result (f 12) (f 13) d (f 14) W U Z Q)) : derives G (result f W U Z Q).
Proof.
 assert (HB:derives G (Le (ArithmeticStandardReadbackBudget.normal_bound (f 12) (f 13) d) (bound f))).
 { eapply transitive;[|exact HC];eapply transitive;apply extend_left. }
 pose proof (push 1 (ArithmeticStandardReadbackBudget.normal_bound (f 12) (f 13) d) G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite ArithmeticStandardReadbackBudget.normal_bound_rename,bound_rename in PB.
 unfold ArithmeticFixedStandardReadback.result in HR;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR];unfold raise;rewrite result_rename.
 eapply (introduce _ (fun z=>up 1 (f z)) (up 1 W) (up 1 U) (up 1 Z) (up 1 Q) (Var 0)).
 - eapply transitive;[|relax PB].
   pose proof (variable_bound 1 (ArithmeticStandardReadbackBudget.normal_bound (f 12) (f 13) d) G 0 ltac:(lia)) as BV;unfold up in BV;rewrite ArithmeticStandardReadbackBudget.normal_bound_rename in BV;relax BV.
 - apply here.
Defined.
Definition normal_target G f (HC:derives G (conditions f))
 (HN:derives G (ArithmeticNormalizedFacts.fact (f 3) (Succ (f 2)) ArithmeticNormalizedProgram.Normal [f 12;f 14])) : derives G (ArithmeticNormalizedFacts.fact (f 8) (Succ (carrier f)) ArithmeticNormalizedProgram.Normal [f 12;f 14]).
Proof. apply and_intro.
 - eapply transitive;[eapply and_left;exact HN|apply successor_monotone,normal_cover].
 - eapply ArithmeticPositiveMonotonicity.use_included;[exact (normal_included G f HC)|eapply and_left;exact HN|eapply and_right;exact HN]. Defined.
Definition parameters (f:nat->term) d z:=match z with
 |0=>carrier f|1=>f 7|2=>carrier f|3=>f 8|4=>carrier f|5=>f 9|6=>carrier f|7=>f 10|8=>f 12|9=>f 13|10=>d|_=>f 14 end.
Definition from_count G f d W U Z Q (HC:derives G (conditions f))
 (HN:derives G (ArithmeticNormalizedFacts.fact (f 3) (Succ (f 2)) ArithmeticNormalizedProgram.Normal [f 12;f 14]))
 (HD:derives G (destination f W U Z Q))
 (BD:derives G (Le d (work f (f 6))))
 (HF:derives G (ArithmeticStandardProgram.fact (carrier f) (f 10) (f 12) (f 13) d (f 14))) : derives G (result f W U Z Q).
Proof.
 pose proof (main G f HC) as MC.
 assert (HI:derives G (ArithmeticStandardReadbackBudget.inputs (parameters f d))).
 { unfold ArithmeticStandardReadbackBudget.inputs;apply and_intro;[|exact (normal_target G f HC HN)].
   unfold ArithmeticUniformStandardBound.inputs;cbn [parameters].
   apply and_intro;[exact (ArithmeticStandardChainSyntax.original G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MC)|].
   apply and_intro;[exact (ArithmeticStandardChainSyntax.normal G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MC)|].
   apply and_intro;[exact (ArithmeticStandardChainSyntax.head G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MC)|].
   apply and_intro;[exact (ArithmeticStandardChainSyntax.standard G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MC)|].
   apply and_intro;[exact (main_scope G f HC)|exact HF]. }
 pose proof (ArithmeticFixedStandardReadback.tower_bound G (fields f) (f 12) (f 13) d (context_fields G f HC) (source_fields G f HC) (work_fields G f (f 6) d (reflexive G _) BD)) as CB.
 eapply (from_readback G f d W U Z Q CB).
 eapply (ArithmeticFixedStandardReadback.construct G (parameters f d) W U Z Q HI);
 [eapply and_left;exact HD|eapply and_left;eapply and_right;exact HD| |].
 - eapply transitive;[apply extend_right|eapply transitive;[exact CB|eapply and_left;do 2 eapply and_right;exact HD]].
 - eapply transitive;[eapply transitive;[apply extend_right|apply extend_left]|eapply transitive;[exact CB|do 3 eapply and_right;exact HD]].
Defined.
Definition from_standard G f W U Z Q (HC:derives G (conditions f))
 (HN:derives G (ArithmeticNormalizedFacts.fact (f 3) (Succ (f 2)) ArithmeticNormalizedProgram.Normal [f 12;f 14]))
 (HD:derives G (destination f W U Z Q))
 (HR:derives G (ArithmeticFixedHistorySyntax.result f)) : derives G (result f W U Z Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite conditions_rename in PC.
 pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite ArithmeticNormalizedFacts.fact_rename in PN;cbn [rename_term map] in PN.
 pose proof (renaming _ _ Datatypes.S HD) as PD;rewrite destination_rename in PD.
 pose proof (and_right _ _ _ HR) as EX;unfold ArithmeticStandardBoundedPrefix.result in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite result_rename.
 eapply (from_count _ (fun z=>shift_term (f z)) (Var 0) (shift_term W) (shift_term U) (shift_term Z) (shift_term Q));
 [relax PC|relax PN|relax PD| |].
 - unfold shift_term;rewrite <-(work_rename f (f 6) Datatypes.S);eapply and_left;apply here.
 - unfold shift_term;rewrite <-carrier_rename;eapply and_right;apply here.
Defined.
Definition from_point G f W U Z Q (HM:derives G (models f))
 (SC:derives G (fact (f 1) (Succ (f 0)) Scope [f 12;f 13]))
 (HN:derives G (ArithmeticNormalizedFacts.fact (f 3) (Succ (f 2)) ArithmeticNormalizedProgram.Normal [f 12;f 14]))
 (HD:derives G (destination f W U Z Q))
 (HH:derives G (ArithmeticNormalHistorySyntax.point (f 4) (f 5) (f 12) (f 13) (f 14) (f 6) (f 16) (f 15))) : derives G (result f W U Z Q).
Proof. eapply from_standard;[exact (ArithmeticFixedHistoryInitial.ready G f HM SC HH)|exact HN|exact HD|exact (ArithmeticFixedHistoryInitial.from_point G f HM SC HH)]. Defined.
Definition from_history G f W U Z Q (HM:derives G (models f))
 (SC:derives G (fact (f 1) (Succ (f 0)) Scope [f 12;f 13]))
 (HN:derives G (ArithmeticNormalizedFacts.fact (f 3) (Succ (f 2)) ArithmeticNormalizedProgram.Normal [f 12;f 14]))
 (HD:derives G (destination f W U Z Q))
 (HH:derives G (ArithmeticNormalHistorySyntax.result (f 4) (f 5) (f 12) (f 13) (f 14) (f 6))) : derives G (result f W U Z Q).
Proof.
 pose proof (push 2 (ArithmeticNormalHistorySyntax.storage (f 4)) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 2 (ArithmeticNormalHistorySyntax.storage (f 4)) G _ SC) as PSC;unfold raise in PSC;rewrite fact_rename in PSC;cbn [rename_term map] in PSC.
 pose proof (push 2 (ArithmeticNormalHistorySyntax.storage (f 4)) G _ HN) as PHN;unfold raise in PHN;rewrite ArithmeticNormalizedFacts.fact_rename in PHN;cbn [rename_term map] in PHN.
 pose proof (push 2 (ArithmeticNormalHistorySyntax.storage (f 4)) G _ HD) as PHD;unfold raise in PHD;rewrite destination_rename in PHD;cbn [rename_term map] in PHD.
 unfold ArithmeticNormalHistorySyntax.result in HH;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HH];unfold raise;rewrite result_rename.
 eapply (from_point _ (ArithmeticFixedHistoryInitial.parameters (fun z=>up 2 (f z)) (Var 1) (Var 0)) (up 2 W) (up 2 U) (up 2 Z) (up 2 Q));
 [relax PHM|relax PSC|relax PHN|relax PHD|apply here].
Defined.
Definition inputs (f:nat->term):=And (models f) (And (fact (f 1) (Succ (f 0)) Scope [f 12;f 13])
 (And (ArithmeticNormalizedFacts.fact (f 3) (Succ (f 2)) ArithmeticNormalizedProgram.Normal [f 12;f 14])
 (And (destination f (f 15) (f 16) (f 17) (f 18))
 (ArithmeticNormalHistorySyntax.result (f 4) (f 5) (f 12) (f 13) (f 14) (f 6))))).
Definition construct G f (HI:derives G (inputs f)) : derives G (result f (f 15) (f 16) (f 17) (f 18)).
Proof. eapply (from_history G f (f 15) (f 16) (f 17) (f 18));
 [eapply and_left;exact HI|eapply and_left;eapply and_right;exact HI|eapply and_left;do 2 eapply and_right;exact HI|eapply and_left;do 3 eapply and_right;exact HI|do 4 eapply and_right;exact HI]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 19 (Imp (inputs (fun z=>Var (18-z))) (result (fun z=>Var (18-z)) (Var 3) (Var 2) (Var 1) (Var 0))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 19 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticFixedHistoryReadback.
Print Assumptions ArithmeticFixedHistoryReadback.closed.
Print Assumptions ArithmeticFixedHistoryReadback.from_history.
