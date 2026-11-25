(** Graded source windows for sorts, conversions, and variables, including
    agreement of an arbitrary input prefix with the variable’s actual declaration. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketWindow ArithmeticSourcePacketAccess ArithmeticSourceJudgmentFields ArithmeticSourcePacketIntroduction ArithmeticSourceTreeInduction ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceCanonicalUse ArithmeticTypedSourceCanonicalSyntax ArithmeticTermTowerBounds ArithmeticSourceStageConstruction ArithmeticSourceStructuralRules ArithmeticSourcePremiseInduction ArithmeticSourceModelWitnesses ArithmeticSourceBottomModels.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticTypedSourceGradeWindow ArithmeticTypedSourceGradeCases ArithmeticSourceCommonImages ArithmeticSourceEqualityPackets ArithmeticSourceLocations ArithmeticSourceStageUse ArithmeticSourceStageSelection ArithmeticTypedSourceGradeOrigins ArithmeticTypedSourceImageContext.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticTypedSourceGradeUse ArithmeticTypedSourceLiteralGrade ArithmeticTypedSourceCanonicalGrade ArithmeticTypedSourceCanonicalRules ArithmeticTypedSourceVariableRank ArithmeticTypedSourceCanonicalStep ArithmeticTypedSourceRankedPrefix ArithmeticTypedSourceContextOrigin ArithmeticSourceWindowLeaves ArithmeticSourceWindowBudget ArithmeticSourceCommonImages.
Module ArithmeticTypedSourceGradedLeaves.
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

Local Abbreviation grade:=ArithmeticTypedSourceGradeCertificate.grade.
Local Abbreviation output:=ArithmeticSourcePacketWindow.output.
Local Abbreviation claim:=ArithmeticSourcePacketAccess.claim.
Local Abbreviation cap e c:= (Le (ArithmeticTermTowerBounds.iterate 177 c) (e 0)).

Local Abbreviation covered:=ArithmeticTypedSourceGradeWindow.covered.
Local Abbreviation template:=ArithmeticTypedSourceGradeWindow.template.
Local Abbreviation prefix:=ArithmeticSourcePacketAccess.prefix.
Local Abbreviation fields:=ArithmeticSourcePacketAccess.bound_fields.
Local Abbreviation stage:=ArithmeticSourcePacketWindow.stage.

Definition packet G b e a c z C t u A (H:derives G (ArithmeticSourcePacketWindow.covered e c (claim b z C t u A)))
 (T:derives G (source e c (claim b z C t u A))) (FB:fields G e a) (SL:derives G (Le (Add (a 0) c) (a 1)))
 (SG:derives G (stage e a)) (PR:derives G (prefix e a z C)):derives G (ArithmeticSourcePacketAccess.value b (output a) (a 14) (a 15) t u A).
Proof. pose proof (ArithmeticSourceJudgmentFields.chosen _ b e a z C t u A FB SG (reflects _ _ _ (field_bound _ _ _ _ _ 1 T))) as B.
 destruct b;[eapply (ArithmeticSourcePacketAccess.extract _ true e a c z C t u A)|eapply (ArithmeticSourcePacketAccess.extract _ false e a c z C t t A)];eassumption.
Defined.
Definition sorted G b e c z C t u a (F:derives G (source e c (claim b z C t u (sort a))))
 (H:derives G (ArithmeticSourcePacketWindow.covered e c (claim b z C t u (sort a)))):derives G (covered e c (claim b z C t u (sort a))).
Proof.
 apply ArithmeticTypedSourceGradeUse.close;intros J f win m FB SL SG PR.
 pose proof (m _ F) as T;rewrite source_rename,ArithmeticSourcePacketAccess.claim_rename in T.
 pose proof (m _ H) as Y;rewrite ArithmeticSourcePacketWindow.covered_rename,ArithmeticSourcePacketAccess.claim_rename in Y.
 pose proof (packet J b (acted f e) win _ _ _ _ _ _ Y T FB SL SG PR) as V.
 unfold sort in V|-*;rewrite ArithmeticArgumentPruning.unary_rename in V|-*.
 eapply ArithmeticTypedSourceGradeCases.sorted_classifier;[eapply ArithmeticSourceWindowBudget.last_model;exact SG|].
 eapply ArithmeticSourceCommonImages.left_packet;eapply ArithmeticSourceCommonImages.as_equality;exact V.
Defined.
Definition converted G b e c d z C t u A B g v (M:ArithmeticSourceTreeInduction.certificate G e)
 (CD:derives G (Le d c)) (L:derives G (Le g c)) (N:derives G (fact (e 1) (Succ (e 0)) Natural [g;v]))
 (CH:derives G (child ArithmeticSourcePacketWindow.template e d (claim true z C A B (sort g)))):
 derives G (covered e c (claim b z C t u B)).
Proof.
 apply ArithmeticTypedSourceGradeUse.close;intros J f win m FB SL SG PR.
 pose proof (m _ M) as MM;rewrite model_rename in MM. pose proof (m _ N) as NN;rewrite fact_rename in NN.
 pose proof (m _ CH) as H;rewrite child_rename,ArithmeticSourcePacketAccess.claim_rename in H;unfold sort in H;rewrite ArithmeticArgumentPruning.unary_rename in H.
 eapply (ArithmeticTypedSourceGradeCases.written J _ _ _ _ (rename_term f g) (rename_term f v));[eapply ArithmeticSourceWindowBudget.last_model;exact SG|eapply (ArithmeticSourceWindowLeaves.numeric J (acted f e) win (rename_term f c));[exact MM|exact SG|exact SL|exact NN]|exact (m _ L)|].
 apply (ArithmeticSourceCommonImages.left_packet _ _ _ _ _ (rename_term f A)),ArithmeticSourceEqualityPackets.symmetric.
 eapply (ArithmeticSourceJudgmentFields.request J true (acted f e) win);[exact H|exact FB| |exact SG|exact PR].
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact (m _ CD)|exact SL].
Defined.
Definition from_bundle G W R P c z C d n D i A
 (M:derives G (model W R (Succ W))) (MP:derives G (conditions P)) (CAP:derives G (Le (ArithmeticTermTowerBounds.iterate 177 c) W))
 (N:derives G (fact R (Succ W) Natural [z;n])) (CT:derives G (fact R (Succ W) Context [n;C]))
 (LK:derives G (fact R (Succ W) Lookup [C;i;A])) (F:derives G (fact R (Succ W) Tree [c;tj z C (unary TVar d) A]))
 (PR:derives G (ArithmeticTypedSourceImagePrefix.prefix W R P n C D))
 (PK:derives G (ArithmeticTypedSourceImages.packet P n D (unary TVar d) A))
 (X:derives G (ArithmeticTypedSourceCanonicalSyntax.bundle W R P c (tj z C (unary TVar d) A))):
 derives G (grade P n D A c).
Proof.
 pose proof (ArithmeticTypedSourceVariableRank.coordinates G W R c ArithmeticTypedSourceContextOrigin.type_case z C (pair_term (unary TVar d) A) n M F N) as B.
 eapply (ArithmeticTypedSourceCanonicalUse.open_prefix G W R P c ArithmeticTypedSourceContextOrigin.type_case z C (pair_term (unary TVar d) A));[exact X|].
 intros J f n0 D0 m NN PP;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename.
 pose proof (m _ M) as MM;rewrite model_rename in MM. pose proof (m _ MP) as MQ;rewrite conditions_rename in MQ.
 pose proof (m _ N) as NV;rewrite fact_rename in NV. pose proof (m _ CT) as CX;rewrite fact_rename in CX.
 pose proof (m _ LK) as LL;rewrite fact_rename in LL. pose proof (m _ PK) as PP0;rewrite ArithmeticTypedSourceImages.packet_rename in PP0.
 pose proof (m _ PR) as PX;rewrite ArithmeticTypedSourceImagePrefix.prefix_rename in PX.
 pose proof (m _ B) as BB;cbn [rename_formula] in BB. pose proof (m _ CAP) as CP;cbn [rename_formula] in CP;rewrite ArithmeticTermTowerBounds.iterate_rename in CP.
 pose proof (ArithmeticTypedSourceCanonicalStep.reindex _ _ _ _ _ _ _ _ _ (ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ MM NN NV) PP) as RP.
 eapply ArithmeticTypedSourceGradeCases.align;[exact MQ| |eapply ArithmeticTypedSourceGradeCases.variable;[exact MQ|exact RP|exact LL]|exact PP0].
 eapply ArithmeticTypedSourceCanonicalGrade.compact_agreement;[exact MM|exact MQ|exact CX|eapply and_left;exact BB|eapply and_right;exact BB|eapply transitive;[apply ArithmeticTypedSourceCanonicalGrade.workspace_tower|exact CP]|exact PX|eapply ArithmeticTypedSourceRankedPrefix.forget;exact RP].
Defined.
Definition variable G e c z C d n i A (M:ArithmeticSourceTreeInduction.certificate G e) (RM:derives G (ArithmeticSourceStageConstruction.room e))
 (CAP:derives G (cap e c)) (Y:derives G (before (property ArithmeticSourcePacketWindow.template e) c))
 (N:derives G (fact (e 1) (Succ (e 0)) Natural [z;n])) (CT:derives G (fact (e 1) (Succ (e 0)) Context [n;C]))
 (LK:derives G (fact (e 1) (Succ (e 0)) Lookup [C;i;A])) (F:derives G (source e c (tj z C (unary TVar d) A)))
 (H:derives G (ArithmeticSourcePacketWindow.covered e c (tj z C (unary TVar d) A))):
 derives G (covered e c (tj z C (unary TVar d) A)).
Proof.
 apply (ArithmeticTypedSourceGradeUse.close _ false e c z C (unary TVar d) (unary TVar d) A);intros J f win m FB SL SG PR.
 pose proof (m _ M) as MM;rewrite model_rename in MM. pose proof (m _ RM) as RR;rewrite ArithmeticSourceStageConstruction.room_rename in RR.
 pose proof (m _ CAP) as CP;cbn [rename_formula] in CP;rewrite ArithmeticTermTowerBounds.iterate_rename in CP.
 pose proof (m _ Y) as YY;rewrite before_rename,property_rename in YY. pose proof (m _ N) as NV;rewrite fact_rename in NV.
 pose proof (m _ CT) as CX;rewrite fact_rename in CX. pose proof (m _ LK) as LL;rewrite fact_rename in LL.
 pose proof (m _ F) as FF;rewrite source_rename,ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in FF.
 pose proof (m _ H) as HH;rewrite ArithmeticSourcePacketWindow.covered_rename,ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in HH.
 eapply (from_bundle J _ _ (output win) _ _ _ (rename_term f d) (win 14) (win 15) (rename_term f i));[
 exact MM|eapply ArithmeticSourceWindowBudget.last_model;exact SG|exact CP|eapply and_left;exact PR| |exact LL|exact FF| | |].
 - eapply two_equal;[eapply ArithmeticNaturalFunctionality.natural_unique;[exact MM|exact NV|eapply and_left;exact PR]|apply eq_reflexivity|exact CX].
 - eapply ArithmeticTypedSourceImageContext.prefix_up;[eapply ArithmeticSourceWindowBudget.includes;[exact SG|exact SL]|eapply and_right;exact PR].
 - eapply (packet _ false (acted f e) win _ _ _ _ (rename_term f d));[exact HH|exact FF|exact FB|exact SL|exact SG|exact PR].
 - eapply (ArithmeticTypedSourceCanonicalRules.reconstruct J (acted f e) (rename_term f c) _ (ArithmeticSourceLocations.prior win) (ArithmeticSourceLocations.later win));[exact MM|exact RR|exact FF|exact YY|eapply and_left;exact SG|eapply ArithmeticSourceLocations.input_at;[exact SG|exact FB|exact SL]|eapply ArithmeticSourceLocations.output_at;[exact SG|exact FB]|exact SL].
Defined.
End ArithmeticTypedSourceGradedLeaves.
Print Assumptions ArithmeticTypedSourceGradedLeaves.variable.
Print Assumptions ArithmeticTypedSourceGradedLeaves.converted.
