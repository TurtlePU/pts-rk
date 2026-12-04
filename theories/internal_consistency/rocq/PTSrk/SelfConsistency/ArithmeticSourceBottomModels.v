From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticSourcePremiseInduction ArithmeticTypedSourceImagePrefix ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketWindow ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticWorkerBodyRows ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax ArithmeticNumeralDeductions ArithmeticProductComparison.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowBudget ArithmeticSourcePacketAccess ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImageContext ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLeafBudget ArithmeticNaturalHeadRecovery ArithmeticNaturalFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowLeaves ArithmeticSourceStructuralRules ArithmeticSourcePacketIntroduction ArithmeticSourceTreeInduction ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBottomReadback ArithmeticSourceJudgmentFields ArithmeticSourceRootReserve.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomObservation ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews.
Module ArithmeticSourceBottomModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.

Import ArithmeticClauseInvariant.ArithmeticClauseInvariant.
(** The original carrier/table, source certificate/subject, supplied tower,
    initial index and digit, terminal digit, and initial model seed. *)
Definition frame (p:nat->term):=formulas [
 model (p 0) (p 1) (Succ (p 0));fact (p 1) (Succ (p 0)) Tree [p 2;ArithmeticTypedSourceTreeViews.bottom_claim (p 3)];
 ArithmeticTowerSyntax.segment (p 4) (p 5) (p 6) (p 7);
 ArithmeticBoundedDigits.digitF (p 7) (p 6) (p 8) (p 9);
 ArithmeticBoundedDigits.digitF (p 7) (p 6) (p 4) (p 10);
 Le (Add (p 8) (p 2)) (p 4);Le (p 0) (p 9);
 Le (ArithmeticTypedModelSyntax.syntax_limit (p 11)) (p 9);Le (ArithmeticTypedModelSyntax.normal_limit (p 11)) (p 9);
 Le (p 0) (p 11);Le (p 11) (p 5);Le (p 9) (p 5);Le (p 10) (p 5)].
Definition tables s R N U A:=formulas [conditions (ArithmeticTypedModelSyntax.instance s R N U A);
 Le R (ArithmeticTypedModelSyntax.storage s);Le N (ArithmeticTypedModelSyntax.storage s);Le U (ArithmeticTypedModelSyntax.storage s);Le A (ArithmeticTypedModelSyntax.storage s)].
Lemma frame_rename p f:rename_formula f (frame p)=frame (acted f p).
Proof. unfold frame;cbn [formulas rename_formula];rewrite model_rename,fact_rename,ArithmeticTowerRowSyntax.segment_rename,!ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ArithmeticTypedModelSyntax.syntax_limit_rename,ArithmeticTypedModelSyntax.normal_limit_rename;
 cbn [map rename_term];rewrite ArithmeticTypedSourceTreeViews.claim_rename;reflexivity. Qed.
Lemma tables_rename s R N U A f:rename_formula f (tables s R N U A)=tables (rename_term f s) (rename_term f R) (rename_term f N) (rename_term f U) (rename_term f A).
Proof. unfold tables;cbn [formulas rename_formula];rewrite conditions_rename,ArithmeticTypedModelSyntax.instance_rename,ArithmeticTypedModelSyntax.storage_rename;reflexivity. Qed.
Local Ltac pull H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in pull K].
Definition with_tables G s B (C:forall J f R N U A,ArithmeticSourceModelWitnesses.extends G J f->
 derives J (tables (rename_term f s) R N U A)->derives J (rename_formula f B)):derives G B.
Proof. apply (ArithmeticSourceModelWitnesses.with_model G s B);intros J f R N U A m BR BN BU BA P;apply (C J f R N U A m).
 unfold tables;repeat (apply and_intro;[assumption|]);apply eq_reflexivity. Defined.
Definition sound G p (cases:ArithmeticSourceTreeInduction.rule_cases ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient) (F:derives G (frame p)):
 derives G (ArithmeticSourcePacketWindow.covered (ArithmeticSourceBottomObservation.environment (p 0) (p 1) (p 4) (p 5) (p 6) (p 7)) (p 2) (ArithmeticTypedSourceTreeViews.bottom_claim (p 3))).
Proof.
 rewrite <-ArithmeticSourcePacketWindow.template_exact;eapply (ArithmeticSourceTreeInduction.tree _ ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient);[exact ArithmeticSourcePacketWindow.template_bounded|exact cases| |pull F|pull F].
 unfold ArithmeticSourceTreeInduction.assumptions,ArithmeticSourceBottomObservation.ambient;cbn [subst_formula];unfold ArithmeticSourceModelWitnesses.limit;rewrite ArithmeticTermTowerBounds.iterate_subst;apply eq_reflexivity.
Defined.
Definition covered_root (p:nat->term):=ArithmeticSourcePacketWindow.covered (ArithmeticSourceBottomObservation.environment (p 0) (p 1) (p 4) (p 5) (p 6) (p 7)) (p 2) (ArithmeticTypedSourceTreeViews.bottom_claim (p 3)).
Lemma covered_root_rename p f:rename_formula f (covered_root p)=covered_root (acted f p).
Proof. unfold covered_root;rewrite ArithmeticSourcePacketWindow.covered_rename,ArithmeticTypedSourceTreeViews.claim_rename;rewrite <-!ArithmeticSourcePacketWindow.template_exact;apply ArithmeticSourcePremiseInduction.result_ext;intro i;apply ArithmeticSourceBottomObservation.rename_environment. Qed.
Definition installed_with G p R N U A R' N' U' A' (C:derives G (covered_root p)) (F:derives G (frame p))
 (P:derives G (tables (p 11) R N U A)) (Q:derives G (tables (p 10) R' N' U' A')):derives G Bot.
Proof.
 assert (L:derives G (Le (p 4) (p 5))) by (eapply and_left;let H:=constr:(and_right _ _ _ (and_right _ _ _ F)) in exact (and_left _ _ _ H)).
 assert (I0:derives G (Le (p 8) (p 5))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|];eapply transitive;[|exact L];pull F).
 assert (E:derives G (Le (atom GEmpty) (p 5))).
 { eapply transitive;[apply (ArithmeticNumeralDeductions.order 256 26);lia|].
   eapply transitive;[eapply (ArithmeticSourceRootReserve.large _ (p 0) (p 1) (p 2) (ArithmeticTypedSourceTreeViews.bottom_claim (p 3)));pull F|].
   eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 (and_left _ _ _ (and_right _ _ _ F)))|].
   apply (transitive G (p 0) (p 11) (p 5));pull F. }
 pose proof (ArithmeticSourceModelWitnesses.cap G (p 5)) as B.
 assert (CS:derives G (Le (ArithmeticTypedModelSyntax.storage (p 11)) (ArithmeticSourceModelWitnesses.limit (p 5)))) by (apply ArithmeticSourceModelWitnesses.storage;pull F).
 assert (CT:derives G (Le (ArithmeticTypedModelSyntax.storage (p 10)) (ArithmeticSourceModelWitnesses.limit (p 5)))) by (apply ArithmeticSourceModelWitnesses.storage;pull F).
 eapply (ArithmeticSourceBottomObservation.observe G (p 0) (p 1) (p 4) (p 5) (p 6) (p 7) (p 2) (p 3) (p 8) (p 9) (p 10) (p 11) R N U A (p 10) R' N' U' A').
 all:try solve [pull F|pull P|pull Q|apply ArithmeticOrderDeductions.reflexive|exact C].
 unfold ArithmeticSourceBottomObservation.witness_list;cbn [ArithmeticTypedSourceLeafPackets.fits].
 repeat (apply and_intro;[first [apply ArithmeticOrderDeductions.zero|apply (transitive G _ (p 5) _);[first [assumption|pull F]|exact B]|
 apply (transitive G _ (ArithmeticTypedModelSyntax.storage (p 11)) _);[pull P|exact CS]|apply (transitive G _ (ArithmeticTypedModelSyntax.storage (p 10)) _);[pull Q|exact CT]]|]);apply eq_reflexivity.
Defined.
Definition installed G p R N U A R' N' U' A' (cases:ArithmeticSourceTreeInduction.rule_cases ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient) (F:derives G (frame p))
 (P:derives G (tables (p 11) R N U A)) (Q:derives G (tables (p 10) R' N' U' A')):derives G Bot.
Proof. exact (installed_with G p R N U A R' N' U' A' (sound G p cases F) F P Q). Defined.
Definition second_with G p R N U A (C:derives G (covered_root p)) (F:derives G (frame p)) (P:derives G (tables (p 11) R N U A)):derives G Bot.
Proof.
 apply (with_tables G (p 10) Bot);intros J f R' N' U' A' m Q.
 pose proof (m _ F) as FF;rewrite frame_rename in FF;pose proof (m _ P) as PP;rewrite tables_rename in PP.
 pose proof (m _ C) as CC;rewrite covered_root_rename in CC.
 exact (installed_with J (acted f p) _ _ _ _ _ _ _ _ CC FF PP Q).
Defined.
Definition second G p R N U A (cases:ArithmeticSourceTreeInduction.rule_cases ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient) (F:derives G (frame p)) (P:derives G (tables (p 11) R N U A)):derives G Bot.
Proof. exact (second_with G p R N U A (sound G p cases F) F P). Defined.
Theorem observed G p (C:derives G (covered_root p)) (F:derives G (frame p)):derives G Bot.
Proof.
 apply (with_tables G (p 11) Bot);intros J f R N U A m P.
 pose proof (m _ F) as FF;rewrite frame_rename in FF;pose proof (m _ C) as CC;rewrite covered_root_rename in CC;exact (second_with J (acted f p) _ _ _ _ CC FF P).
Qed.
Theorem refute G p (cases:ArithmeticSourceTreeInduction.rule_cases ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient) (F:derives G (frame p)):derives G Bot.
Proof. exact (observed G p (sound G p cases F) F). Qed.
End ArithmeticSourceBottomModels.
Print Assumptions ArithmeticSourceBottomModels.refute.
Print Assumptions ArithmeticSourceBottomModels.observed.
