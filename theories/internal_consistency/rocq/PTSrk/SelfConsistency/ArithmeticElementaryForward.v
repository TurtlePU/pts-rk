(** Construct all fixed helper models once and eliminate them from forward readback. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticElementaryForwardSyntax ArithmeticElementaryForwardModels ArithmeticStandardChainSyntax ArithmeticNormalStepProgram ArithmeticFixedForwardSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryForwardSteps ArithmeticModelTelescope ArithmeticFiniteSetActions.
Module ArithmeticElementaryForward.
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

Import ArithmeticElementaryForwardSyntax.ArithmeticElementaryForwardSyntax ArithmeticElementaryForwardModels.ArithmeticElementaryForwardModels.
Import ArithmeticModelTelescope.ArithmeticModelTelescope.
Definition requests C B M D E:=[Original C;Normalized (up 1 C) (Var 0) (up 1 C);Head (up 2 C) (Var 0) (up 2 C);Standard (up 3 C) (Var 0) (up 3 C);Original (up 4 B);Normalized (up 5 M) (Var 0) (up 5 B);Head (up 6 M) (Var 0) (up 6 M);Standard (up 7 M) (Var 0) (up 7 M);Nodes (up 8 D);Original (up 9 E);Normalized (up 10 E) (Var 0) (up 10 E);Head (up 11 E) (Var 0) (up 11 E);Standard (up 12 E) (Var 0) (up 12 E)].
Lemma certificates_ready C B M D E : certificates (requests C B M D E)=And (And (Le (Var 12) (ArithmeticFiniteSetActions.capacity (Succ (up 13 C)))) (certificate (Original (up 13 C)) (Var 12))) (And (And (Le (Var 11) (ArithmeticFiniteSetActions.capacity (Succ (up 13 C)))) (certificate (Normalized (up 13 C) (Var 12) (up 13 C)) (Var 11))) (And (And (Le (Var 10) (ArithmeticFiniteSetActions.capacity (Succ (up 13 C)))) (certificate (Head (up 13 C) (Var 11) (up 13 C)) (Var 10))) (And (And (Le (Var 9) (ArithmeticFiniteSetActions.capacity (Succ (up 13 C)))) (certificate (Standard (up 13 C) (Var 10) (up 13 C)) (Var 9))) (And (And (Le (Var 8) (ArithmeticFiniteSetActions.capacity (Succ (up 13 B)))) (certificate (Original (up 13 B)) (Var 8))) (And (And (Le (Var 7) (ArithmeticFiniteSetActions.capacity (Succ (up 13 M)))) (certificate (Normalized (up 13 M) (Var 8) (up 13 B)) (Var 7))) (And (And (Le (Var 6) (ArithmeticFiniteSetActions.capacity (Succ (up 13 M)))) (certificate (Head (up 13 M) (Var 7) (up 13 M)) (Var 6))) (And (And (Le (Var 5) (ArithmeticFiniteSetActions.capacity (Succ (up 13 M)))) (certificate (Standard (up 13 M) (Var 6) (up 13 M)) (Var 5))) (And (And (Le (Var 4) (ArithmeticFiniteSetActions.capacity (Succ (up 13 D)))) (certificate (Nodes (up 13 D)) (Var 4))) (And (And (Le (Var 3) (ArithmeticFiniteSetActions.capacity (Succ (up 13 E)))) (certificate (Original (up 13 E)) (Var 3))) (And (And (Le (Var 2) (ArithmeticFiniteSetActions.capacity (Succ (up 13 E)))) (certificate (Normalized (up 13 E) (Var 3) (up 13 E)) (Var 2))) (And (And (Le (Var 1) (ArithmeticFiniteSetActions.capacity (Succ (up 13 E)))) (certificate (Head (up 13 E) (Var 2) (up 13 E)) (Var 1))) (And (And (Le (Var 0) (ArithmeticFiniteSetActions.capacity (Succ (up 13 E)))) (certificate (Standard (up 13 E) (Var 1) (up 13 E)) (Var 0))) (Eq Zero Zero))))))))))))).
Proof. unfold requests,certificates;cbn [length];unfold raise;cbn [rename_formula];rewrite !certificate_rename;cbn [map_request rename_term];unfold shift_term,up,storage,carrier,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite !rename_term_comp;reflexivity. Qed.

Definition raised_base f:=And
 (ArithmeticStandardChainSyntax.common (up 13 (main f)) (Var 12) (Var 11) (Var 10) (Var 9))
 (And (ArithmeticStandardChainSyntax.chain (up 13 (original f)) (up 13 (steps f)) (up 13 (steps f)) (up 13 (steps f)) (Var 8) (Var 7) (Var 6) (Var 5))
 (And (ArithmeticTermNodesProgram.model (up 13 (counts f)) (Var 4))
 (ArithmeticStandardChainSyntax.common (up 13 (history_carrier f)) (Var 3) (Var 2) (Var 1) (Var 0)))).
Lemma raised_base_ready f : raised_base f=base (fun z=>up 13 (f z)) (fun z=>Var (12-z)).
Proof. unfold raised_base,base,up;rewrite main_rename,original_rename,steps_rename,counts_rename,history_carrier_rename;reflexivity. Qed.
Definition construct G f (HI:derives G (inputs f)) (HD:derives G (destination f)) : derives G (result f).
Proof.
 pose (qs:=requests (main f) (original f) (steps f) (counts f) (history_carrier f)).
 pose proof (ArithmeticModelTelescope.push qs G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI;cbn [qs requests length] in PI.
 pose proof (ArithmeticModelTelescope.push qs G _ HD) as PD;unfold raise in PD;rewrite destination_rename in PD;cbn [qs requests length] in PD.
 eapply (ArithmeticModelTelescope.use_certificates G qs).
 unfold raise;rewrite result_rename;cbn [qs requests length].
 match goal with |-derives ?CTX _=>pose proof (eq_rect _ (fun A=>derives CTX A)
   (here (ArithmeticModelTelescope.context qs G) (certificates qs)) _
   (certificates_ready (main f) (original f) (steps f) (counts f) (history_carrier f))) as HM end.
 match goal with |-derives ?C _=>assert (HB:derives C (raised_base f)) end.
 { unfold raised_base.
   unfold ArithmeticStandardChainSyntax.common,ArithmeticStandardChainSyntax.chain.
   apply and_intro;[apply and_intro;[eapply and_right;eapply and_left;exact HM|apply and_intro;[eapply and_right;eapply and_left;do 1 eapply and_right;exact HM|apply and_intro;[eapply and_right;eapply and_left;do 2 eapply and_right;exact HM|eapply and_right;eapply and_left;do 3 eapply and_right;exact HM]]]|].
   apply and_intro;[apply and_intro;[eapply and_right;eapply and_left;do 4 eapply and_right;exact HM|apply and_intro;[eapply and_right;eapply and_left;do 5 eapply and_right;exact HM|apply and_intro;[eapply and_right;eapply and_left;do 6 eapply and_right;exact HM|eapply and_right;eapply and_left;do 7 eapply and_right;exact HM]]]|].
   apply and_intro;[eapply and_right;eapply and_left;do 8 eapply and_right;exact HM|apply and_intro;[eapply and_right;eapply and_left;do 9 eapply and_right;exact HM|apply and_intro;[eapply and_right;eapply and_left;do 10 eapply and_right;exact HM|apply and_intro;[eapply and_right;eapply and_left;do 11 eapply and_right;exact HM|eapply and_right;eapply and_left;do 12 eapply and_right;exact HM]]]].
 }
 match type of HB with derives ?C ?A=>pose proof (eq_rect A (fun B=>derives C B) HB _ (raised_base_ready f)) as HBR end.
 eapply (ArithmeticElementaryForwardSteps.with_base _ (fun z=>up 13 (f z)) (fun z=>Var (12-z)));[exact HBR| |].

 - relax PI.
 - relax PD.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 15
 (Imp (inputs (fun z=>Var (14-z)))
 (Imp (destination (fun z=>Var (14-z))) (result (fun z=>Var (14-z))))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 15 apply all_intro;do 2 apply imp_intro;apply construct;[apply under,here|apply here]. Defined.
End ArithmeticElementaryForward.
Print Assumptions ArithmeticElementaryForward.closed.
Print Assumptions ArithmeticElementaryForward.construct.
