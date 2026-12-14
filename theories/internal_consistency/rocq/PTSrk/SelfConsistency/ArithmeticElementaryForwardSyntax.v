(** Data-only bounds and the original input for constructed forward ReadN. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope ArithmeticStandardBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardInitial ArithmeticFixedForwardIteration ArithmeticFixedForwardInvariant ArithmeticFixedHistoryBudget ArithmeticFixedHistorySyntax ArithmeticFixedHistoryReadback ArithmeticFixedHistoryInitial ArithmeticFixedStandardReadback ArithmeticStandardRecoveryCapacity ArithmeticTermTowerBounds ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticDomainDeductions ArithmeticSuccessorDeductions ArithmeticClauseAssignments.
Module ArithmeticElementaryForwardSyntax.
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
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticClauseAssignments.ArithmeticClauseAssignments.
(** f: old B,R,N,H,S,n,t,i,c,j,u,destination W,U,Z,Q. *)
Definition seed (f:nat->term):=Add (f 5) (Add (f 6) (Add (f 8) (f 10))).
Definition main (f:nat->term):=ArithmeticFixedForwardBudget.common (seed f) (f 7) (f 9).
Definition original (f:nat->term):=ArithmeticFixedForwardBudget.original (seed f) (f 7) (f 9).
Definition steps (f:nat->term):=ArithmeticFixedForwardBudget.step (seed f) (f 7) (f 9).
Definition counts (f:nat->term):=ArithmeticFixedForwardBudget.counts (seed f) (f 7) (f 9).
Definition history_raw f:=Add (original f) (Add (steps f) (steps f)).
Definition history_work (f:nat->term):=ArithmeticAffineIterationEnvelope.value (history_raw f) Zero (f 7).
Definition history_fields (f:nat->term):=Add (history_raw f) (Add (f 7) (history_work f)).
Definition history_carrier f:=Add (history_raw f) (Add (ArithmeticStandardBounds.limit (original f)) (ArithmeticTermTowerBounds.iterate ArithmeticStandardRecoveryCapacity.fixed_height (history_fields f))).
Definition bound f:=ArithmeticTermTowerBounds.iterate ArithmeticFixedStandardReadback.fixed_height (history_fields f).
Lemma seed_rename f rho : rename_term rho (seed f)=seed (fun z=>rename_term rho (f z)).
Proof. unfold seed;cbn [rename_term];reflexivity. Qed.
Lemma seed_subst f sigma : subst_term sigma (seed f)=seed (fun z=>subst_term sigma (f z)).
Proof. unfold seed;cbn [subst_term];reflexivity. Qed.
Lemma main_rename f rho : rename_term rho (main f)=main (fun z=>rename_term rho (f z)).
Proof. unfold main;cbn [rename_term];rewrite !ArithmeticFixedForwardBudget.common_rename,!seed_rename;reflexivity. Qed.
Lemma main_subst f sigma : subst_term sigma (main f)=main (fun z=>subst_term sigma (f z)).
Proof. unfold main;cbn [subst_term];rewrite !ArithmeticFixedForwardBudget.common_subst,!seed_subst;reflexivity. Qed.
Lemma original_rename f rho : rename_term rho (original f)=original (fun z=>rename_term rho (f z)).
Proof. unfold original;cbn [rename_term];rewrite !ArithmeticFixedForwardBudget.original_rename,!seed_rename;reflexivity. Qed.
Lemma original_subst f sigma : subst_term sigma (original f)=original (fun z=>subst_term sigma (f z)).
Proof. unfold original;cbn [subst_term];rewrite !ArithmeticFixedForwardBudget.original_subst,!seed_subst;reflexivity. Qed.
Lemma steps_rename f rho : rename_term rho (steps f)=steps (fun z=>rename_term rho (f z)).
Proof. unfold steps;cbn [rename_term];rewrite !ArithmeticFixedForwardBudget.step_rename,!seed_rename;reflexivity. Qed.
Lemma steps_subst f sigma : subst_term sigma (steps f)=steps (fun z=>subst_term sigma (f z)).
Proof. unfold steps;cbn [subst_term];rewrite !ArithmeticFixedForwardBudget.step_subst,!seed_subst;reflexivity. Qed.
Lemma counts_rename f rho : rename_term rho (counts f)=counts (fun z=>rename_term rho (f z)).
Proof. unfold counts;cbn [rename_term];rewrite !ArithmeticFixedForwardBudget.counts_rename,!seed_rename;reflexivity. Qed.
Lemma counts_subst f sigma : subst_term sigma (counts f)=counts (fun z=>subst_term sigma (f z)).
Proof. unfold counts;cbn [subst_term];rewrite !ArithmeticFixedForwardBudget.counts_subst,!seed_subst;reflexivity. Qed.
Lemma history_raw_rename f rho : rename_term rho (history_raw f)=history_raw (fun z=>rename_term rho (f z)).
Proof. unfold history_raw;cbn [rename_term];rewrite !original_rename,!steps_rename;reflexivity. Qed.
Lemma history_raw_subst f sigma : subst_term sigma (history_raw f)=history_raw (fun z=>subst_term sigma (f z)).
Proof. unfold history_raw;cbn [subst_term];rewrite !original_subst,!steps_subst;reflexivity. Qed.
Lemma history_work_rename f rho : rename_term rho (history_work f)=history_work (fun z=>rename_term rho (f z)).
Proof. unfold history_work;cbn [rename_term];rewrite !ArithmeticAffineIterationEnvelope.value_rename,!history_raw_rename;reflexivity. Qed.
Lemma history_work_subst f sigma : subst_term sigma (history_work f)=history_work (fun z=>subst_term sigma (f z)).
Proof. unfold history_work;cbn [subst_term];rewrite !ArithmeticAffineIterationEnvelope.value_subst,!history_raw_subst;reflexivity. Qed.
Lemma history_fields_rename f rho : rename_term rho (history_fields f)=history_fields (fun z=>rename_term rho (f z)).
Proof. unfold history_fields;cbn [rename_term];rewrite !history_raw_rename,!history_work_rename;reflexivity. Qed.
Lemma history_fields_subst f sigma : subst_term sigma (history_fields f)=history_fields (fun z=>subst_term sigma (f z)).
Proof. unfold history_fields;cbn [subst_term];rewrite !history_raw_subst,!history_work_subst;reflexivity. Qed.
Lemma history_carrier_rename f rho : rename_term rho (history_carrier f)=history_carrier (fun z=>rename_term rho (f z)).
Proof. unfold history_carrier;cbn [rename_term];rewrite !history_raw_rename,!ArithmeticStandardBounds.limit_rename,!original_rename,!ArithmeticTermTowerBounds.iterate_rename,!history_fields_rename;reflexivity. Qed.
Lemma history_carrier_subst f sigma : subst_term sigma (history_carrier f)=history_carrier (fun z=>subst_term sigma (f z)).
Proof. unfold history_carrier;cbn [subst_term];rewrite !history_raw_subst,!ArithmeticStandardBounds.limit_subst,!original_subst,!ArithmeticTermTowerBounds.iterate_subst,!history_fields_subst;reflexivity. Qed.
Lemma bound_rename f rho : rename_term rho (bound f)=bound (fun z=>rename_term rho (f z)).
Proof. unfold bound;cbn [rename_term];rewrite !ArithmeticTermTowerBounds.iterate_rename,!history_fields_rename;reflexivity. Qed.
Lemma bound_subst f sigma : subst_term sigma (bound f)=bound (fun z=>subst_term sigma (f z)).
Proof. unfold bound;cbn [subst_term];rewrite !ArithmeticTermTowerBounds.iterate_subst,!history_fields_subst;reflexivity. Qed.
(** g: main R,N,H,S; helper U,V,K,X,D; history U,Z,H,S; step Qv,Qh. *)
Definition forward (f g:nat->term) z:=match z with
 |0=>seed f|1=>f 7|2=>f 9|3=>g 0|4=>g 1|5=>g 2|6=>g 3|7=>g 4|8=>g 5|9=>g 6|10=>g 7|11=>g 13|12=>g 8|13=>f 5|_=>f 8 end.
Definition history (f g:nat->term) z:=match z with
 |0=>original f|1=>g 4|2=>steps f|3=>g 5|4=>steps f|5=>g 13|6=>f 7|7=>g 9|8=>g 10|9=>g 11|10=>g 12|11=>g 14|12=>f 5|13=>f 10|_=>f 8 end.
Definition inputs (f:nat->term):=And (ArithmeticForwardState.state (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10))
 (fact (f 1) (Succ (f 0)) Scope [f 5;f 6]).
Definition destination (f:nat->term):=And (model (f 11) (f 12) (Succ (f 11)))
 (And (ArithmeticNormalizedFacts.model (f 13) (f 12) (Succ (f 11)) (f 14) (Succ (f 13)))
 (And (Le (bound f) (f 11)) (Le (bound f) (f 13)))).
Definition result (f:nat->term):=exists_block 1 (bound f)
 (ArithmeticNormalizedFacts.fact (up 1 (f 14)) (Succ (up 1 (f 13))) ArithmeticNormalizedProgram.ReadN [up 1 (f 5);up 1 (f 10);Var 0;up 1 (f 8)]).
Lemma inputs_rename f rho : rename_formula rho (inputs f)=inputs (fun z=>rename_term rho (f z)).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticForwardState.state_rename,fact_rename;reflexivity. Qed.
Lemma destination_rename f rho : rename_formula rho (destination f)=destination (fun z=>rename_term rho (f z)).
Proof. unfold destination;cbn [rename_formula];rewrite (model_rename (f 11) (f 12) (Succ (f 11)) rho), (ArithmeticNormalizedFacts.model_rename (f 13) (f 12) (Succ (f 11)) (f 14) (Succ (f 13)) rho);cbn [rename_term];rewrite !bound_rename;reflexivity. Qed.
Lemma result_rename f rho : rename_formula rho (result f)=result (fun z=>rename_term rho (f z)).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,bound_rename,ArithmeticNormalizedFacts.fact_rename;cbn [rename_term map];rewrite !up_rename;reflexivity. Qed.
Definition data n t i c j u z : term:=match z with 5=>n|6=>t|7=>i|8=>c|9=>j|10=>u|_=>Zero end.
Definition limit n t i c j u:=bound (data n t i c j u).
Lemma limit_subst n t i c j u sigma : subst_term sigma (limit n t i c j u)=limit (subst_term sigma n) (subst_term sigma t) (subst_term sigma i) (subst_term sigma c) (subst_term sigma j) (subst_term sigma u).
Proof. unfold limit;rewrite bound_subst;reflexivity. Qed.
Definition fixed_height:=ArithmeticTermTowerBounds.height (limit (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)).
Definition tower_bound G A n t i c j u (HN:derives G (Le n A)) (HT:derives G (Le t A)) (HI:derives G (Le i A)) (HC:derives G (Le c A)) (HJ:derives G (Le j A)) (HU:derives G (Le u A)) : derives G (Le (limit n t i c j u) (ArithmeticTermTowerBounds.iterate fixed_height A)).
Proof. pose (sigma:=fun z=>match z with 0=>n|1=>t|2=>i|3=>c|4=>j|_=>u end).
 assert (HB:forall z,derives G (Le (sigma z) A)) by (intros [|[|[|[|[|z]]]]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (limit (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)) G sigma A HB) as HR;rewrite limit_subst in HR;exact HR. Defined.
End ArithmeticElementaryForwardSyntax.
Print Assumptions ArithmeticElementaryForwardSyntax.tower_bound.
