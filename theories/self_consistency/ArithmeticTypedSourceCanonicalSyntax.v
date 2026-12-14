(** A bounded source-tree invariant for reconstructing a graded auxiliary prefix on the supplied interval. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomModels ArithmeticSourceModelWitnesses ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLocations ArithmeticSourceBinderSchedule.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageConstruction ArithmeticAdditionAssociativity ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageSelection ArithmeticGroundHornSyntax ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceApplicationCases
 ArithmeticTypedSourceSuppliedApplication ArithmeticTypedSourceWorkerTransfer ArithmeticTypedSourceImageContext
 ArithmeticSourceCommonImages ArithmeticTypedSingleSetup ArithmeticSourceLeafRules ArithmeticSourceStructuralRules.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceFunctionHeads ArithmeticTypedLiftSetup ArithmeticTypedSourceBinderPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGradeOrigins ArithmeticTypingFunctionality ArithmeticNumericFiniteModel ArithmeticTypedSourceSuppliedBeta ArithmeticRigidReadback.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePrefixAgreement ArithmeticTypedSourceContextTyping ArithmeticFusedContextRecovery ArithmeticContextLookupModelSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticCallTowerHeights ArithmeticInterchangeCarrier ArithmeticScopePolynomialRecovery ArithmeticOffsetShiftEnvelopes ArithmeticSerializationBounds ArithmeticShiftEnvelopes ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceRankedPrefix ArithmeticSourceStageConstruction.
Module ArithmeticTypedSourceCanonicalSyntax.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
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


Import ArithmeticTypedSourceContextOrigin.ArithmeticTypedSourceContextOrigin.
Local Abbreviation WTemplate := ArithmeticSourcePacketWindow.template.
Local Abbreviation out := ArithmeticSourcePacketWindow.output.
Definition witnessed W R P c j z C u n D:=And (possible j z C u)
 (And (fact R (Succ W) Natural [z;n]) (ArithmeticTypedSourceRankedPrefix.prefix c W R P n C D)).
Definition bound W P:=Add W (normal_bound P).
Definition bundle W R P c j:=ArithmeticBoundedQuantifierBlocks.exists_block 5 (bound W P)
 (witnessed (up 5 W) (up 5 R) (up_parameters 5 P) (up 5 c) (up 5 j) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma witnessed_rename W R P c j z C u n D f:rename_formula f (witnessed W R P c j z C u n D)=witnessed (rename_term f W) (rename_term f R) (rename_parameters f P) (rename_term f c) (rename_term f j) (rename_term f z) (rename_term f C) (rename_term f u) (rename_term f n) (rename_term f D).
Proof. unfold witnessed,possible;cbn [rename_formula];rewrite !form_rename,fact_rename,ArithmeticTypedSourceRankedPrefix.prefix_rename;reflexivity. Qed.
Lemma witnessed_subst W R P c j z C u n D f:subst_formula f (witnessed W R P c j z C u n D)=witnessed (subst_term f W) (subst_term f R) (subst_parameters f P) (subst_term f c) (subst_term f j) (subst_term f z) (subst_term f C) (subst_term f u) (subst_term f n) (subst_term f D).
Proof. unfold witnessed,possible;cbn [subst_formula];rewrite !form_subst,fact_subst,ArithmeticTypedSourceRankedPrefix.prefix_subst;reflexivity. Qed.
Lemma bundle_rename W R P c j f:rename_formula f (bundle W R P c j)=bundle (rename_term f W) (rename_term f R) (rename_parameters f P) (rename_term f c) (rename_term f j).
Proof. unfold bundle;rewrite block_rename,witnessed_rename,!up_rename,up_parameters_rename;reflexivity. Qed.
Lemma bundle_subst W R P c j f:subst_formula f (bundle W R P c j)=bundle (subst_term f W) (subst_term f R) (subst_parameters f P) (subst_term f c) (subst_term f j).
Proof. unfold bundle;rewrite ArithmeticGroundHornSyntax.block_subst,witnessed_subst,!lifted_up,up_parameters_subst;reflexivity. Qed.
Definition eligible e c:=before (property WTemplate e) c.
Lemma eligible_rename e c f:rename_formula f (eligible e c)=eligible (acted f e) (rename_term f c).
Proof. unfold eligible;rewrite before_rename,property_rename;reflexivity. Qed.
Lemma row_ext I e x c (E:forall k,e k=x k):row I e c=row I x c.
Proof.
 unfold row,BAll,source,acted;rewrite (E 0),(E 1);f_equal;f_equal;f_equal;apply result_ext;intro k;rewrite E;reflexivity.
Qed.
Lemma property_substitution I e s:subst_formula (lift_subst s) (property I e)=property I (replaced s e).
Proof. unfold property;rewrite row_subst;apply row_ext;intro i;unfold acted,replaced;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma prefix_substitution A c s:subst_formula s (before A c)=before (subst_formula (lift_subst s) A) (subst_term s c).
Proof. unfold before,BAll;cbn [subst_formula subst_term];rewrite ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma eligible_subst e c s:subst_formula s (eligible e c)=eligible (replaced s e) (subst_term s c).
Proof. unfold eligible;rewrite prefix_substitution,property_substitution;reflexivity. Qed.
Definition inspect e c j a:=Imp (Le (Add (a 0) c) (a 1)) (Imp (ArithmeticSourcePacketWindow.stage e a) (bundle (e 0) (e 1) (out a) c j)).
Definition covered e c j:=ArithmeticBoundedQuantifierBlocks.alls 21 (e 2) (inspect (fun i=>up 21 (e i)) (up 21 c) (up 21 j) Var).
Lemma inspect_rename e c j a f:rename_formula f (inspect e c j a)=inspect (acted f e) (rename_term f c) (rename_term f j) (acted f a).
Proof. unfold inspect;cbn [rename_formula];rewrite ArithmeticSourcePacketWindow.stage_rename,bundle_rename,ArithmeticSourcePacketWindow.output_rename;reflexivity. Qed.
Lemma inspect_subst e c j a s:subst_formula s (inspect e c j a)=inspect (replaced s e) (subst_term s c) (subst_term s j) (replaced s a).
Proof. unfold inspect;cbn [subst_formula];rewrite ArithmeticSourcePacketWindow.stage_subst,bundle_subst,ArithmeticSourcePacketWindow.output_subst;reflexivity. Qed.
Lemma inspect_ext e a x y c j (E:forall z,e z=x z) (K:forall z,z<21->a z=y z):inspect e c j a=inspect x c j y.
Proof. unfold inspect,ArithmeticSourcePacketWindow.stage,ArithmeticSourcePacketWindow.input,ArithmeticSourcePacketWindow.output;repeat rewrite E;repeat match goal with |-context[a ?i]=>rewrite (K i) by lia end;reflexivity. Qed.
Lemma covered_rename e c j f:rename_formula f (covered e c j)=covered (acted f e) (rename_term f c) (rename_term f j).
Proof. unfold covered;rewrite all_block_rename,inspect_rename,!up_rename;f_equal;apply inspect_ext;[intro z;apply up_rename|intro z;intro K;unfold acted;cbn [rename_term];rewrite lift_many_before by lia;reflexivity]. Qed.
Lemma covered_subst e c j s:subst_formula s (covered e c j)=covered (replaced s e) (subst_term s c) (subst_term s j).
Proof. unfold covered;rewrite ArithmeticUniversalBlocks.block_subst,inspect_subst,!lifted_up;f_equal;apply inspect_ext;[intro z;apply lifted_up|intro z;intro K;unfold replaced;cbn [subst_term];apply lifts_before;exact K]. Qed.
Definition template:=Imp (eligible (fun z=>Var (S(S z))) (Var 1)) (covered (fun z=>Var (S(S z))) (Var 1) (Var 0)).
Lemma exact_template e c j:result template e c j=Imp (eligible e c) (covered e c j).
Proof. unfold result,template;cbn [subst_formula];rewrite eligible_subst,covered_subst;reflexivity. Qed.
Lemma bounded_template:bounded template.
Proof. apply bounded_imp;[apply bounded_all,bounded_imp;[constructor|apply property_bounded,ArithmeticSourcePacketWindow.template_bounded]|].
 apply alls_bounded;unfold inspect,ArithmeticSourcePacketWindow.stage.
 repeat first [apply ArithmeticTypedLiftModelActions.normal_conditions_bounded|apply ArithmeticTowerSyntax.segment_bounded|apply ArithmeticBoundedDigits.digit_bounded|apply ArithmeticTypedSourceRankedPrefix.prefix_bounded|apply fact_bounded|apply exists_bounded|progress unfold witnessed,possible|apply bounded_or|apply bounded_and|apply bounded_imp|constructor].
Qed.
Definition observe G e c j a (FB:ArithmeticSourcePacketAccess.bound_fields G e a) (P:derives G (covered e c j)):derives G (inspect e c j a).
Proof. pose proof (ArithmeticUniversalBlocks.assigned 21 G (e 2) _ a FB P) as H;rewrite inspect_subst,!assign_up in H;erewrite inspect_ext in H;[exact H|intro i;apply assign_up|intros i K;apply assign_before;exact K]. Defined.
Definition close G e c j (F:forall J f a,ArithmeticSourceModelWitnesses.extends G J f->ArithmeticSourcePacketAccess.bound_fields J (acted f e) a->
 derives J (Le (Add (a 0) (rename_term f c)) (a 1))->derives J (ArithmeticSourcePacketWindow.stage (acted f e) a)->
 derives J (bundle ((acted f e) 0) ((acted f e) 1) (out a) (rename_term f c) (rename_term f j))):derives G (covered e c j).
Proof.
 unfold covered;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold inspect;apply imp_intro,imp_intro.
 apply (F _ (fun i=>21+i) Var);[intros A H;do 2 apply under;apply push;exact H|intros i H;do 2 apply under;apply ArithmeticClauseAssignments.variable_bound;exact H|apply under,here|apply here].
Defined.
Definition pack G W R P c k z C v n D (J:derives G (fact R (Succ W) Tree [c;form k z C v]))
 (NV:derives G (fact R (Succ W) Natural [z;n])) (H:derives G (ArithmeticTypedSourceRankedPrefix.prefix c W R P n C D)):derives G (bundle W R P c (form k z C v)).
Proof.
 pose (r:=match k with wf_case=>Zero|_=>v end);pose proof (below G k z C v) as B.
 pose proof (reflects G _ _ (field_bound _ _ _ _ _ 1 J)) as BJ.
 eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun i=>match i with 0=>D|1=>n|2=>r|3=>C|_=>z end)).
 - intros [|[|[|[|[|i]]]]] K;try lia.
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 1 (and_left _ _ _ H))|apply extend_left].
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 1 NV)|apply extend_right].
   + eapply transitive;[|apply extend_right];eapply transitive;[eapply and_right;eapply and_right;exact B|exact BJ].
   + eapply transitive;[|apply extend_right];eapply transitive;[eapply and_left;eapply and_right;exact B|exact BJ].
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 NV)|apply extend_right].
 - rewrite witnessed_subst,!assign_up,parameters_assign;cbn [subst_term];apply and_intro;[|apply and_intro;assumption].
   destruct k;[apply or_left|apply or_right,or_left|apply or_right,or_right];apply eq_reflexivity.
Defined.
End ArithmeticTypedSourceCanonicalSyntax.
Print Assumptions ArithmeticTypedSourceCanonicalSyntax.bounded_template.
Print Assumptions ArithmeticTypedSourceCanonicalSyntax.pack.
