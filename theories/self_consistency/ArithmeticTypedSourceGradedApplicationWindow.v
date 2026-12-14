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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceApplicationCases
 ArithmeticTypedSourceSuppliedApplication ArithmeticTypedSourceWorkerTransfer ArithmeticTypedSourceImageContext
 ArithmeticSourceCommonImages ArithmeticTypedSingleSetup ArithmeticSourceLeafRules ArithmeticSourceStructuralRules.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceApplicationWindow ArithmeticSourcePacketIntroduction ArithmeticSourcePremiseInduction.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGradeRuleBasis ArithmeticTypedSourceGradeWindow ArithmeticTypedSourceGradeUse ArithmeticTypedSourceGradedApplication ArithmeticTypedSourceBoundedSupport ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceCanonicalUse ArithmeticTypedSourceLiteralApplication ArithmeticSourceTreeInduction ArithmeticSourceModelWitnesses.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticTermTowerBounds.
From PTSrk.SelfConsistency Require Import ArithmeticSourceApplicationContext.
Module ArithmeticTypedSourceGradedApplicationWindow.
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

Local Abbreviation fs:=(nat->term).

Local Abbreviation window:=ArithmeticSourcePacketWindow.covered.
Local Abbreviation graded:=ArithmeticTypedSourceGradeWindow.covered.
Local Abbreviation grade:=ArithmeticTypedSourceGradeCertificate.grade.
Local Abbreviation cap e c:= (Le (ArithmeticTermTowerBounds.iterate 177 c) (e 0)).
Local Abbreviation rule_code:=ArithmeticTypedSourceApplicationWindow.rule_code.
Local Abbreviation child_end:=ArithmeticTypedSourceApplicationWindow.child_end.
Local Abbreviation fields:=ArithmeticTypedSourceApplicationWindow.fields.
Definition value (grades b:bool) P n D t u A K:=if grades then grade P n D A K else ArithmeticSourcePacketAccess.value b P n D t u A.
Lemma value_rename grades b P n D t u A K f:rename_formula f (value grades b P n D t u A K)=value grades b (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f u) (rename_term f A) (rename_term f K).
Proof. destruct grades;[apply ArithmeticTypedSourceGradeCertificate.grade_rename|apply ArithmeticSourcePacketAccess.value_rename]. Qed.
Definition cover (grades:bool):=if grades then graded else window.
Definition interface (goal:forall (G:list formula) (e:fs) (mid last:ArithmeticSourceLocations.location) (p:fs) (s d c z C:term),Type):=forall G b (e:fs) first mid last i d c r z C (p:fs) s,
 ArithmeticSourceTreeInduction.certificate G e->derives G (ArithmeticSourceStageConstruction.room e)->derives G (ArithmeticSourceLocations.supplied e)->
 derives G (ArithmeticSourceLocations.begins e first)->derives G (ArithmeticSourceStageConstruction.funded e mid)->derives G (ArithmeticSourceLocations.ends e last)->
 derives G (Eq (ArithmeticSourceLocations.index first) i)->derives G (Eq (ArithmeticSourceLocations.index mid) (child_end i d))->
 derives G (Le (Add i c) (ArithmeticSourceLocations.index last))->derives G (Le (Add (ArithmeticSourceLocations.index mid) (ArithmeticTypedSourceApplicationReserve.reserve r d)) (ArithmeticSourceLocations.index last))->
 derives G (fact (e 1) (Succ (e 0)) Substitute [Zero;p 4;p 7;s])->
 derives G (Eq (rule_code b z C (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)) r)->
 derives G (source e c (ArithmeticSourcePacketAccess.claim b z C (binary TApp (p 2) (p 4)) (binary TApp (p 3) (p 5)) s))->
 derives G (And (fact (e 1) (Succ (e 0)) Natural [z;p 0]) (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (ArithmeticSourceLocations.at_model first) (p 0) C (p 1)))->
 derives G (child ArithmeticSourcePacketWindow.template e d (ArithmeticSourcePacketAccess.claim b z C (p 2) (p 3) (pi (p 6) (p 7))))->
 derives G (child ArithmeticSourcePacketWindow.template e d (ArithmeticSourcePacketAccess.claim b z C (p 4) (p 5) (p 6)))->
 derives G (ArithmeticSourceEqualityPackets.equality (ArithmeticSourceLocations.at_model mid) (p 0) (p 1) (p 2) (p 3) (pi (p 6) (p 7)))->
 derives G (ArithmeticSourceEqualityPackets.equality (ArithmeticSourceLocations.at_model mid) (p 0) (p 1) (p 4) (p 5) (p 6)) ->
 goal G e mid last p s d c z C.
Definition work:=interface (fun G e mid last p _ d _ _ _=>ArithmeticTypedSourceBoundedSupport.provision G e (ArithmeticSourceLocations.at_model mid) (ArithmeticSourceLocations.at_model last) p d).
Definition direct_with rich:=interface (fun G e mid last p s d c z C=>derives G (ArithmeticSourceApplicationContext.guard rich e c z C)->derives G (grade (ArithmeticSourceLocations.at_model mid) (p 0)(p 1)(pi (p 6)(p 7)) d)->
 derives G (And (ArithmeticTypedSourceApplicationDispatch.out (ArithmeticSourceLocations.at_model last) p s) (grade (ArithmeticSourceLocations.at_model last)(p 0)(p 1) s d))).
Definition direct:=direct_with true.
Definition provided_with rich (W:work):direct_with rich.
Proof.
 intros G b e first mid last i d c r z C p s M room seg beg paid en ei em within rest sub0 code0 src prefix0 cf cu ef eu extra gd.
 pose proof (W G b e first mid last i d c r z C p s M room seg beg paid en ei em within rest sub0 code0 src prefix0 cf cu ef eu) as V.
 apply and_intro;[exact (ArithmeticTypedSourceBoundedSupport.application G e _ _ p s d M sub0 ef eu gd V)|exact (ArithmeticTypedSourceGradedApplication.finish G e _ _ p s d M sub0 ef eu gd V)].
Defined.
Definition provided:=provided_with true.
Definition at_middle_guard rich G grades b (e:fs) first mid last i d c r n D z C f f2 u u2 A B s
 (R:direct_with rich) (extra:derives G (ArithmeticSourceApplicationContext.guard rich e c z C)) (CAP:derives G (cap e d)) (DC:derives G (Le d c)) (M:ArithmeticSourceTreeInduction.certificate G e) (RM:derives G (ArithmeticSourceStageConstruction.room e)) (SG:derives G (ArithmeticSourceLocations.supplied e))
 (FI:derives G (ArithmeticSourceLocations.begins e first)) (MI:derives G (ArithmeticSourceStageConstruction.funded e mid)) (LA:derives G (ArithmeticSourceLocations.ends e last))
 (EI:derives G (Eq (ArithmeticSourceLocations.index first) i)) (EM:derives G (Eq (ArithmeticSourceLocations.index mid) (child_end i d)))
 (LC:derives G (Le (Add i c) (ArithmeticSourceLocations.index last))) (REST:derives G (Le (Add (ArithmeticSourceLocations.index mid) (ArithmeticTypedSourceApplicationReserve.reserve r d)) (ArithmeticSourceLocations.index last)))
 (SUB:derives G (fact (e 1) (Succ (e 0)) Substitute [Zero;u;B;s]))
 (R0:derives G (Eq (rule_code b z C f f2 u u2 A B) r))
 (PARENT:derives G (source e c (ArithmeticSourcePacketAccess.claim b z C (binary TApp f u) (binary TApp f2 u2) s)))
 (HF:derives G (child ArithmeticTypedSourceGradeWindow.template e d (ArithmeticSourcePacketAccess.claim b z C f f2 (pi A B))))
 (HU:derives G (child ArithmeticTypedSourceGradeWindow.template e d (ArithmeticSourcePacketAccess.claim b z C u u2 A)))
 (PX:derives G (And (fact (e 1) (Succ (e 0)) Natural [z;n]) (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (ArithmeticSourceLocations.at_model first) n C D)))
 (BN:derives G (Le n (e 2))) (BD:derives G (Le D (e 2))):derives G
 (value grades b (ArithmeticSourceLocations.at_model last) n D (binary TApp f u) (binary TApp f2 u2) s c).
Proof.
 assert (DIST:derives G (Le (Add (ArithmeticSourceLocations.index first) d) (ArithmeticSourceLocations.index mid))).
 { eapply right_equality;[apply symmetry;exact EM|eapply left_equality;[apply addition_left,symmetry;exact EI|apply reflexive]]. }
 pose proof (ArithmeticTypedSourceGradeUse.old_child _ _ _ _ CAP HF) as OF0;pose proof (ArithmeticTypedSourceGradeUse.old_child _ _ _ _ CAP HU) as OU0.
 pose proof (ArithmeticSourceLocations.infer G b e first mid z C f f2 (pi A B) d n D OF0 SG FI (and_left _ _ _ MI) DIST PX BN BD) as IF.
 pose proof (ArithmeticSourceLocations.infer G b e first mid z C u u2 A d n D OU0 SG FI (and_left _ _ _ MI) DIST PX BN BD) as IU.
 pose (p:=fields n D f (ArithmeticSourceCommonImages.rhs b f f2) u (ArithmeticSourceCommonImages.rhs b u u2) A B).
 pose proof (ArithmeticSourceCommonImages.as_equality _ b _ _ _ _ _ _ IF) as EF.
 pose proof (ArithmeticSourceCommonImages.as_equality _ b _ _ _ _ _ _ IU) as EU.
 assert (GG:derives G (grade (ArithmeticSourceLocations.at_model mid) n D (pi A B) d)).
 { eapply (ArithmeticTypedSourceGradeUse.request G b e (ArithmeticSourceLocations.view first mid n D) d z C f f2);[exact CAP|exact HF| |exact DIST| |exact PX].
   - eapply ArithmeticSourceLocations.field_bounds;[eapply and_left;exact FI|do 2 eapply and_left;exact MI|exact BN|exact BD].
   - eapply ArithmeticSourceLocations.observed_model;[exact FI|eapply and_left;exact MI|exact SG]. }
 assert (X:derives G (And (ArithmeticTypedSourceApplicationDispatch.out (ArithmeticSourceLocations.at_model last) p s) (grade (ArithmeticSourceLocations.at_model last) n D s d))).
 { eapply (R G b e first mid last i d c r z C p s);[exact M|exact RM|exact SG|exact FI|exact MI|exact LA|exact EI|exact EM|exact LC|exact REST|exact SUB|
   destruct b;exact R0|destruct b;exact PARENT|exact PX|destruct b;exact OF0|destruct b;exact OU0|exact EF|exact EU|exact extra|exact GG]. }
 destruct grades.
 - eapply ArithmeticTypedSourceGradeCertificate.transfer;[apply ArithmeticTypedSourceCanonicalUse.same;eapply (ArithmeticSourceLocations.conditions_at G e);eapply and_left;exact LA|exact DC|eapply and_right;exact X].
 - pose proof (and_left _ _ _ X) as Y;destruct b;[exact Y|eapply ArithmeticSourceCommonImages.left_packet;exact Y].
Defined.
Definition within_guard rich G grades b (e a:fs) c d r z C f f2 u u2 A B s
 (WORK:direct_with rich) (extra:derives G (ArithmeticSourceApplicationContext.guard rich e c z C)) (DC:derives G (Le d c)) (CD:derives G (cap e d)) (M:ArithmeticSourceTreeInduction.certificate G e) (RM:derives G (ArithmeticSourceStageConstruction.room e)) (Sg:derives G (ArithmeticSourcePacketWindow.stage e a))
 (FIELDS:ArithmeticSourcePacketAccess.bound_fields G e a) (WALL:derives G (Le (Add (a 0) c) (a 1)))
 (CAP:derives G (Le (Add d (ArithmeticTypedSourceApplicationReserve.reserve r d)) c))
 (SUB:derives G (fact (e 1) (Succ (e 0)) Substitute [Zero;u;B;s]))
 (R0:derives G (Eq (ArithmeticTypedSourceApplicationWindow.rule_code b z C f f2 u u2 A B) r))
 (PARENT:derives G (source e c (ArithmeticSourcePacketAccess.claim b z C (binary TApp f u) (binary TApp f2 u2) s)))
 (HF:derives G (child ArithmeticTypedSourceGradeWindow.template e d (ArithmeticSourcePacketAccess.claim b z C f f2 (pi A B))))
 (HU:derives G (child ArithmeticTypedSourceGradeWindow.template e d (ArithmeticSourcePacketAccess.claim b z C u u2 A)))
 (PX:derives G (ArithmeticSourcePacketAccess.prefix e a z C)):
 derives G (value grades b (ArithmeticSourcePacketWindow.output a) (a 14) (a 15) (binary TApp f u) (binary TApp f2 u2) s c).
Proof.
 pose proof (ArithmeticSourceLocations.input_at G e a c Sg FIELDS WALL) as FIRST;pose proof (ArithmeticSourceLocations.output_at G e a Sg FIELDS) as LAST.
 pose proof (and_left _ _ _ Sg) as SG.
 assert (SUF:derives G (Le (Add (ArithmeticTypedSourceApplicationWindow.child_end (a 0) d) (ArithmeticTypedSourceApplicationReserve.reserve r d)) (a 1))).
 { exact (ArithmeticTypedSourceApplicationWindow.capacity G r d c (a 0) (a 1) CAP WALL). }
 assert (LH:derives G (Le (ArithmeticTypedSourceApplicationWindow.child_end (a 0) d) (e 3))).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|];eapply transitive;[exact SUF|eapply and_left;eapply and_right;exact Sg]. }
 eapply (ArithmeticSourceStageSelection.choose G e (a 0) (ArithmeticTypedSourceApplicationWindow.child_end (a 0) d) (a 2) _ SG RM (ArithmeticAdditionCancellation.extend_right G (a 0) d) LH).
 - eapply and_left;do 4 eapply and_right;exact Sg.
 - eapply and_left;do 2 eapply and_right;exact Sg.
 - intros K rho mid move IDX MID.
   pose proof (move _ M) as MM;rewrite model_rename in MM.
   pose proof (move _ RM) as RR0;rewrite ArithmeticSourceStageConstruction.room_rename in RR0.
   pose proof (move _ SG) as SS;change (derives K (rename_formula rho (ArithmeticSourceLocations.supplied e))) in SS;rewrite ArithmeticSourceLocations.supplied_rename in SS.
   pose proof (move _ FIRST) as FF;rewrite ArithmeticSourceLocations.begins_rename in FF.
   pose proof (move _ LAST) as LL;rewrite ArithmeticSourceLocations.ends_rename in LL.
   pose proof (move _ SUB) as SSU;rewrite fact_rename in SSU.
   pose proof (move _ R0) as CODE;cbn [rename_formula] in CODE;rewrite ArithmeticTypedSourceApplicationWindow.rule_code_rename in CODE.
   pose proof (move _ PARENT) as PAR;rewrite source_rename,ArithmeticSourcePacketAccess.claim_rename,!binary_rename in PAR.
   pose proof (move _ HF) as FI;rewrite child_rename,ArithmeticSourcePacketAccess.claim_rename in FI;unfold pi in FI;rewrite binary_rename in FI.
   pose proof (move _ HU) as UI;rewrite child_rename,ArithmeticSourcePacketAccess.claim_rename in UI.
   pose proof (move _ PX) as FP;rewrite ArithmeticSourcePacketAccess.prefix_rename in FP.
   rewrite value_rename,!binary_rename,ArithmeticSourcePacketWindow.output_rename.
   eapply (at_middle_guard rich K grades b (acted rho e) (ArithmeticSourceLocations.moved rho (ArithmeticSourceLocations.prior a)) mid (ArithmeticSourceLocations.moved rho (ArithmeticSourceLocations.later a)) (rename_term rho (a 0))
    (rename_term rho d) (rename_term rho c) (rename_term rho r) (rename_term rho (a 14)) (rename_term rho (a 15)) (rename_term rho z) (rename_term rho C)
    (rename_term rho f) (rename_term rho f2) (rename_term rho u) (rename_term rho u2) (rename_term rho A) (rename_term rho B) (rename_term rho s)).
   + exact WORK.
   + pose proof (move _ extra) as ex;rewrite ArithmeticSourceApplicationContext.guard_ren in ex;exact ex.
   + pose proof (move _ CD) as CC;cbn [rename_formula] in CC;rewrite ArithmeticTermTowerBounds.iterate_rename in CC;exact CC.
   + exact (move _ DC).
   + exact MM.
   + exact RR0.
   + exact SS.
   + exact FF.
   + exact MID.
   + exact LL.
   + apply eq_reflexivity.
   + rewrite IDX;apply eq_reflexivity.
   + exact (move _ WALL).
   + rewrite IDX;exact (move _ SUF).
   + exact SSU.
   + exact CODE.
   + exact PAR.
   + exact FI.
   + exact UI.
   + exact FP.
   + exact (move _ (FIELDS 14 ltac:(lia))).
   + exact (move _ (FIELDS 15 ltac:(lia))).
Defined.
Definition covered_guard rich G grades b (e:fs) c d r z C f f2 u u2 A B s
 (WORK:direct_with rich) (extra:derives G (ArithmeticSourceApplicationContext.guard rich e c z C)) (DC:derives G (Le d c)) (CD:derives G (cap e d)) (M:ArithmeticSourceTreeInduction.certificate G e) (RM:derives G (ArithmeticSourceStageConstruction.room e)) (CAP:derives G (Le (Add d (ArithmeticTypedSourceApplicationReserve.reserve r d)) c))
 (SUB:derives G (fact (e 1) (Succ (e 0)) Substitute [Zero;u;B;s]))
 (R0:derives G (Eq (ArithmeticTypedSourceApplicationWindow.rule_code b z C f f2 u u2 A B) r))
 (PARENT:derives G (source e c (ArithmeticSourcePacketAccess.claim b z C (binary TApp f u) (binary TApp f2 u2) s)))
 (HF:derives G (child ArithmeticTypedSourceGradeWindow.template e d (ArithmeticSourcePacketAccess.claim b z C f f2 (pi A B))))
 (HU:derives G (child ArithmeticTypedSourceGradeWindow.template e d (ArithmeticSourcePacketAccess.claim b z C u u2 A))):derives G
 (cover grades e c (ArithmeticSourcePacketAccess.claim b z C (binary TApp f u) (binary TApp f2 u2) s)).
Proof.
 destruct grades;[apply (ArithmeticTypedSourceGradeUse.close _ b)|apply (ArithmeticSourcePacketIntroduction.close _ b)];intros K rho a move FIELDS WALL SG PX.
 all:pose proof (move _ CD) as CD1;cbn [rename_formula] in CD1;rewrite ArithmeticTermTowerBounds.iterate_rename in CD1.
 all:pose proof (move _ M) as MM;rewrite model_rename in MM.
 all:pose proof (move _ RM) as ROOM;rewrite ArithmeticSourceStageConstruction.room_rename in ROOM.
 all:pose proof (move _ SUB) as SS;rewrite fact_rename in SS.
 all:pose proof (move _ R0) as CODE;cbn [rename_formula] in CODE;rewrite ArithmeticTypedSourceApplicationWindow.rule_code_rename in CODE.
 all:pose proof (move _ PARENT) as PAR;rewrite source_rename,ArithmeticSourcePacketAccess.claim_rename,!binary_rename in PAR.
 all:pose proof (move _ HF) as PF;rewrite child_rename,ArithmeticSourcePacketAccess.claim_rename in PF;unfold pi in PF;rewrite binary_rename in PF.
 all:pose proof (move _ HU) as PU;rewrite child_rename,ArithmeticSourcePacketAccess.claim_rename in PU.
 all:try rewrite !binary_rename.
 all:first [eapply (within_guard rich K true b (acted rho e) a (rename_term rho c) (rename_term rho d) (rename_term rho r))|eapply (within_guard rich K false b (acted rho e) a (rename_term rho c) (rename_term rho d) (rename_term rho r))];[exact WORK|pose proof (move _ extra) as ex;rewrite ArithmeticSourceApplicationContext.guard_ren in ex;exact ex|exact (move _ DC)|exact CD1|exact MM|exact ROOM|exact SG|exact FIELDS|exact WALL|exact (move _ CAP)|exact SS|exact CODE|exact PAR|exact PF|exact PU|exact PX].
Defined.
Definition paired G e c j (O:derives G (window e c j)) (B:derives G (graded e c j)):derives G (And (window e c j) (graded e c j)).
Proof. apply and_intro;assumption. Defined.
Theorem rule_application_with (WORK:direct):ArithmeticSourceTreeInduction.local ArithmeticTypedSourceGradeWindow.template ArithmeticSourceBottomObservation.ambient ArithmeticCheckerRules.rule_application (fst (snd (snd (snd (snd (snd (snd ArithmeticSourceTreeInduction.all_layouts))))))).
Proof.
 intros G e c cs AM M E0 TR CH T V K;rewrite ArithmeticTypedSourceGradeWindow.exact_template;apply imp_intro.
 match goal with |-derives (?F::?CX) _=>pose proof (here CX F) as C0 end.
 pose proof (ArithmeticSourceTreeInduction.children_below _ _ _ _ _ E0) as DC.
 apply and_intro.
 - eapply (covered_guard true _ false false e c cs _ (Var 0) (Var 1) (Var 6) (Var 6) (Var 7) (Var 7) (Var 4) (Var 5) (Var 8));[
exact WORK|eapply (ArithmeticSourceApplicationContext.build _ true _ c (Var 0)(Var 1)(Var 2));[exact C0|apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application Natural [Var 0;Var 2] 0);[cbn;lia|reflexivity|exact V]|apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application Context [Var 2;Var 1] 1);[cbn;lia|reflexivity|exact V]]|apply under;exact DC|eapply ArithmeticTypedSourceGradeWindow.smaller;[apply under;exact DC|exact C0]|apply under;exact M|apply under;exact (ArithmeticTypedSourceApplicationWindow.source_room G e AM)|apply under;eapply ArithmeticTypedSourceApplicationReserve.parent;[exact E0|apply ArithmeticTypedSourceApplicationReserve.rule]|apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application Substitute [Zero;Var 7;Var 5;Var 8] 6);[cbn;lia|reflexivity|exact V]|apply eq_reflexivity|apply under;exact TR|apply under;eapply and_left;exact K|apply under;eapply and_left;eapply and_right;exact K].
 - eapply (covered_guard true _ true false e c cs _ (Var 0) (Var 1) (Var 6) (Var 6) (Var 7) (Var 7) (Var 4) (Var 5) (Var 8));[
exact WORK|eapply (ArithmeticSourceApplicationContext.build _ true _ c (Var 0)(Var 1)(Var 2));[exact C0|apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application Natural [Var 0;Var 2] 0);[cbn;lia|reflexivity|exact V]|apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application Context [Var 2;Var 1] 1);[cbn;lia|reflexivity|exact V]]|apply under;exact DC|eapply ArithmeticTypedSourceGradeWindow.smaller;[apply under;exact DC|exact C0]|apply under;exact M|apply under;exact (ArithmeticTypedSourceApplicationWindow.source_room G e AM)|apply under;eapply ArithmeticTypedSourceApplicationReserve.parent;[exact E0|apply ArithmeticTypedSourceApplicationReserve.rule]|apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application Substitute [Zero;Var 7;Var 5;Var 8] 6);[cbn;lia|reflexivity|exact V]|apply eq_reflexivity|apply under;exact TR|apply under;eapply and_left;exact K|apply under;eapply and_left;eapply and_right;exact K].
Qed.
Theorem rule_application_equality_with (WORK:direct):ArithmeticSourceTreeInduction.local ArithmeticTypedSourceGradeWindow.template ArithmeticSourceBottomObservation.ambient ArithmeticCheckerRules.rule_application_equality (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ArithmeticSourceTreeInduction.all_layouts))))))))))))))).
Proof.
 intros G e c cs AM M E0 TR CH T V K;rewrite ArithmeticTypedSourceGradeWindow.exact_template;apply imp_intro.
 match goal with |-derives (?F::?CX) _=>pose proof (here CX F) as C0 end.
 pose proof (ArithmeticSourceTreeInduction.children_below _ _ _ _ _ E0) as DC.
 apply and_intro.
 - eapply (covered_guard true _ false true e c cs _ (Var 0) (Var 1) (Var 6) (Var 7) (Var 8) (Var 9) (Var 4) (Var 5) (Var 10));[
exact WORK|eapply (ArithmeticSourceApplicationContext.build _ true _ c (Var 0)(Var 1)(Var 2));[exact C0|apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application_equality Natural [Var 0;Var 2] 0);[cbn;lia|reflexivity|exact V]|apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application_equality Context [Var 2;Var 1] 1);[cbn;lia|reflexivity|exact V]]|apply under;exact DC|eapply ArithmeticTypedSourceGradeWindow.smaller;[apply under;exact DC|exact C0]|apply under;exact M|apply under;exact (ArithmeticTypedSourceApplicationWindow.source_room G e AM)|apply under;eapply ArithmeticTypedSourceApplicationReserve.parent;[exact E0|apply ArithmeticTypedSourceApplicationReserve.rule]|apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application_equality Substitute [Zero;Var 8;Var 5;Var 10] 8);[cbn;lia|reflexivity|exact V]|apply eq_reflexivity|apply under;exact TR|apply under;eapply and_left;exact K|apply under;eapply and_left;eapply and_right;exact K].
 - eapply (covered_guard true _ true true e c cs _ (Var 0) (Var 1) (Var 6) (Var 7) (Var 8) (Var 9) (Var 4) (Var 5) (Var 10));[
exact WORK|eapply (ArithmeticSourceApplicationContext.build _ true _ c (Var 0)(Var 1)(Var 2));[exact C0|apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application_equality Natural [Var 0;Var 2] 0);[cbn;lia|reflexivity|exact V]|apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application_equality Context [Var 2;Var 1] 1);[cbn;lia|reflexivity|exact V]]|apply under;exact DC|eapply ArithmeticTypedSourceGradeWindow.smaller;[apply under;exact DC|exact C0]|apply under;exact M|apply under;exact (ArithmeticTypedSourceApplicationWindow.source_room G e AM)|apply under;eapply ArithmeticTypedSourceApplicationReserve.parent;[exact E0|apply ArithmeticTypedSourceApplicationReserve.rule]|apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application_equality Substitute [Zero;Var 8;Var 5;Var 10] 8);[cbn;lia|reflexivity|exact V]|apply eq_reflexivity|apply under;exact TR|apply under;eapply and_left;exact K|apply under;eapply and_left;eapply and_right;exact K].
Qed.
Definition at_middle G grades b e first mid last i d c r n D z C f f2 u u2 A B s (W:work):=at_middle_guard false G grades b e first mid last i d c r n D z C f f2 u u2 A B s (provided_with false W) (eq_reflexivity _ _).
Definition within G grades b e a c d r z C f f2 u u2 A B s (W:work):=within_guard false G grades b e a c d r z C f f2 u u2 A B s (provided_with false W) (eq_reflexivity _ _).
Definition covered G grades b e c d r z C f f2 u u2 A B s (W:work):=covered_guard false G grades b e c d r z C f f2 u u2 A B s (provided_with false W) (eq_reflexivity _ _).
Definition rule_application  (W:work):=rule_application_with  (provided W).
Definition rule_application_equality  (W:work):=rule_application_equality_with  (provided W).
End ArithmeticTypedSourceGradedApplicationWindow.
Print Assumptions ArithmeticTypedSourceGradedApplicationWindow.rule_application.
Print Assumptions ArithmeticTypedSourceGradedApplicationWindow.rule_application_equality.
