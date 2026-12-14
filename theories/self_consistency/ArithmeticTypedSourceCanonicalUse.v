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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceCanonicalSyntax ArithmeticSourceStageUse ArithmeticSourceBinderPass ArithmeticSourceBinderLayout ArithmeticSourceBinderTrip ArithmeticSourceRootReserve.
Module ArithmeticTypedSourceCanonicalUse.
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

Import ArithmeticTypedSourceCanonicalSyntax.ArithmeticTypedSourceCanonicalSyntax.
Local Abbreviation WTemplate := ArithmeticSourcePacketWindow.template.
Local Abbreviation template := ArithmeticTypedSourceCanonicalSyntax.template.
Definition same G P (M:derives G (conditions P)):derives G (ArithmeticTypedSourceTransfer.includes P P).
Proof. pose proof (ArithmeticTypedSourceTransfer.joint _ _ M) as X;apply and_intro;[exact X|apply and_intro;[exact X|apply and_intro;apply reflexive]]. Defined.
Definition source_equal G K W R P n C C' D (H:derives G (Eq C C')) (F:derives G (ArithmeticTypedSourceRankedPrefix.prefix K W R P n C D)):
 derives G (ArithmeticTypedSourceRankedPrefix.prefix K W R P n C' D).
Proof.
 pose proof (eq_subst G C C' (ArithmeticTypedSourceRankedPrefix.prefix (shift_term K) (shift_term W) (shift_term R) (rename_parameters S P) (shift_term n) (Var 0) (shift_term D))) as E.
 unfold inst in E;rewrite !ArithmeticTypedSourceRankedPrefix.prefix_subst,!parameters_inst,!instantiate_shift_term in E;exact (E H F).
Defined.
Definition open_prefix G W R P c k z C v B (H:derives G (bundle W R P c (form k z C v)))
 (K:forall J f n D,ArithmeticSourceModelWitnesses.extends G J f->derives J (fact (rename_term f R) (Succ (rename_term f W)) Natural [rename_term f z;n])->
 derives J (ArithmeticTypedSourceRankedPrefix.prefix (rename_term f c) (rename_term f W) (rename_term f R) (rename_parameters f P) n (rename_term f C) D)->
 derives J (rename_formula f B)):derives G B.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise.
 match goal with |-derives ?J _=>assert (PT:derives J (witnessed (up 5 W) (up 5 R) (up_parameters 5 P) (up 5 c) (form k (up 5 z) (up 5 C) (up 5 v)) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))) end.
 { unfold up;rewrite <-form_rename;apply here. }
 pose proof (recover _ _ _ _ _ _ _ _ (and_left _ _ _ PT)) as E.
 eapply (K _ (fun i=>5+i) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block| |].
 - eapply two_equal;[apply symmetry;eapply and_left;exact E|apply eq_reflexivity|eapply and_left;eapply and_right;exact PT].
 - eapply source_equal;[apply symmetry;eapply and_right;exact E|do 2 eapply and_right;exact PT].
Defined.
Definition from_result G e c j (H:derives G (result template e c j)) (E:derives G (eligible e c)):derives G (covered e c j).
Proof. rewrite ArithmeticTypedSourceCanonicalSyntax.exact_template in H;eapply imp_elim;[exact H|exact E]. Defined.
Definition child G e c d j B (PR:derives G (eligible e c)) (DC:derives G (Le d c))
 (H:derives G (ArithmeticSourcePremiseInduction.child template e d j))
 (K:forall J f y,ArithmeticSourceModelWitnesses.extends G J f->derives J (Le (Succ y) (rename_term f d))->
 derives J (covered (acted f e) y (rename_term f j))->derives J (ArithmeticSourcePremiseInduction.child WTemplate (acted f e) (rename_term f d) (rename_term f j))->derives J (rename_formula f B)):derives G B.
Proof.
 pose proof (renaming _ _ S PR) as PP;rewrite eligible_rename in PP.
 pose proof (renaming _ _ S DC) as DD;cbn [rename_formula] in DD.
 eapply ex_elim;[exact H|].
 match goal with |-derives (?F::?G) _=>pose proof (here G F) as V end.
 pose proof (and_right _ _ _ V) as Y;pose proof (and_left _ _ _ Y) as L;pose proof (and_left _ _ _ (and_right _ _ _ Y)) as T;pose proof (and_right _ _ _ (and_right _ _ _ Y)) as I.

 assert (CY:derives _ (Le (Succ (Var 0)) (rename_term S c))) by (eapply transitive;[exact L|apply under;exact DD]).
 eapply (K _ S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|exact L| |].
 - eapply from_result;[exact I|];eapply ArithmeticSourceTreeInduction.restrict_before;[apply forget_successor;exact CY|apply under;exact PP].
 - eapply install;[exact L|exact T|];eapply prior;[apply under;exact PP|exact CY|exact T].
Defined.
Definition read G e c j a (H:derives G (covered e c j)) (B:ArithmeticSourcePacketAccess.bound_fields G e a)
 (ST:derives G (ArithmeticSourcePacketWindow.stage e a)) (L:derives G (Le (Add (a 0) c) (a 1))):
 derives G (bundle (e 0) (e 1) (ArithmeticSourcePacketWindow.output a) c j).
Proof. eapply imp_elim;[eapply imp_elim;[exact (observe G e c j a B H)|exact L]|exact ST]. Defined.
Definition window G e c j a b (H:derives G (covered e c j)) (Sg:derives G (ArithmeticSourceLocations.supplied e)) (A:derives G (ArithmeticSourceLocations.begins e a)) (B:derives G (ArithmeticSourceLocations.ends e b))
 (L:derives G (Le (Add (ArithmeticSourceLocations.index a) c) (ArithmeticSourceLocations.index b))):
 derives G (bundle (e 0) (e 1) (ArithmeticSourceLocations.at_model b) c j).
Proof. eapply (read _ _ _ _ (ArithmeticSourceLocations.view a b Zero Zero));[exact H|eapply ArithmeticSourceLocations.field_bounds;[eapply and_left;exact A|eapply and_left;exact B|apply zero|apply zero]|eapply ArithmeticSourceLocations.observed_model;[exact A|exact B|exact Sg]|exact L]. Defined.
Definition bigger G W R P y c k l z C v u (KC:derives G (Le y c)) (M:derives G (conditions P))
 (J:derives G (fact R (Succ W) Tree [c;form k z C v])) (H:derives G (bundle W R P y (form l z C u))):derives G (bundle W R P c (form k z C v)).
Proof.
 eapply open_prefix;[exact H|];intros X f n D m N PF;rewrite bundle_rename,form_rename.
 pose proof (m _ J) as JJ;rewrite fact_rename in JJ;cbn [map] in JJ;rewrite form_rename in JJ.
 pose proof (m _ M) as MM;rewrite conditions_rename in MM.
 eapply pack;[exact JJ|exact N|eapply ArithmeticTypedSourceRankedPrefix.transport;[apply same;exact MM|exact (m _ KC)|exact PF]].
Defined.
Definition inherit G e c d k l z C v u (J:derives G (source e c (form k z C v))) (DC:derives G (Le d c))
 (H:derives G (ArithmeticSourcePremiseInduction.child template e d (form l z C u))):derives G (result template e c (form k z C v)).
Proof.
 rewrite ArithmeticTypedSourceCanonicalSyntax.exact_template;apply imp_intro.
 eapply (child _ e c d);[apply here|apply under;exact DC|apply under;exact H|].
 intros X f y m LY CY O;rewrite covered_rename,form_rename.
 pose proof (m _ (under _ _ _ J)) as JJ;rewrite source_rename,form_rename in JJ.
 pose proof (m _ (under _ _ _ DC)) as D1.
 assert (YC:derives X (Le y (rename_term f c))) by (eapply transitive;[apply forget_successor;exact LY|exact D1]).
 rewrite form_rename in CY.
 apply close;intros X2 g a m2 FB L ST;rewrite form_rename.
 pose proof (m2 _ JJ) as J2;rewrite source_rename,form_rename in J2.
 pose proof (m2 _ CY) as C2;rewrite covered_rename,form_rename in C2.
 eapply bigger;[exact (m2 _ YC)|exact (ArithmeticSourceWindowBudget.last_model _ _ _ ST)|exact J2|].
 eapply read;[exact C2|exact FB|exact ST|eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact (m2 _ YC)|exact L]].
Defined.
Definition empty_head G W R c (F:derives G (fact R (Succ W) Tree [c;cj (nc 0) (atom GEmpty)])):
 derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Wf [Zero;atom GEmpty]) W).
Proof.
 eapply transitive;[|apply reflects;eapply and_left;exact F].
 unfold ArithmeticNormalizedProgram.query,invoke;cbn [ArithmeticNormalizedProgram.slot opcode_number tuple_term].
 apply pair_monotone;[apply ArithmeticNumeralDeductions.order;lia|].
 apply pair_monotone;[apply zero|]. apply pair_monotone;[|apply reflexive];unfold cj,unary,atom.
 eapply transitive;[apply (ArithmeticNumeralDeductions.order 32 26);lia|apply ArithmeticPairDeductions.tag_bound].
Defined.
Definition empty G e c (M:ArithmeticSourceTreeInduction.certificate G e) (T:derives G (source e c (cj (nc 0) (atom GEmpty)))):
 derives G (result template e c (cj (nc 0) (atom GEmpty))).
Proof.
 rewrite ArithmeticTypedSourceCanonicalSyntax.exact_template;apply imp_intro,close;intros X f a m FB L ST.
 pose proof (m _ (under _ _ _ M)) as MM;rewrite model_rename in MM.
 pose proof (m _ (under _ _ _ T)) as TT;rewrite source_rename in TT.
 change (rename_term f (cj (nc 0) (atom GEmpty))) with (cj (nc 0) (atom GEmpty)) in *.
 assert (G0:derives X (Le ((acted f e) 0) (normal_bound (ArithmeticSourcePacketWindow.output a)))).
 { eapply transitive;[exact (ArithmeticSourceWindowBudget.checker_start _ _ _ ST)|].
   eapply transitive;[exact (ArithmeticSourceWindowBudget.pays 0 _ _ _ _ ST (zero _ _) L)|apply ArithmeticTypedModelSyntax.normal_cover]. }
 eapply (pack _ _ _ _ _ wf_case (nc 0) (atom GEmpty) Zero);[exact TT|eapply ArithmeticSourceRootReserve.zero;[exact MM|exact TT]|].
 eapply ArithmeticTypedSourceRankedPrefix.empty;[exact MM|exact (ArithmeticSourceWindowBudget.last_model _ _ _ ST)|eapply transitive;[eapply empty_head;exact TT|exact G0]].
Defined.
End ArithmeticTypedSourceCanonicalUse.
Print Assumptions ArithmeticTypedSourceCanonicalUse.inherit.
Print Assumptions ArithmeticTypedSourceCanonicalUse.empty.
