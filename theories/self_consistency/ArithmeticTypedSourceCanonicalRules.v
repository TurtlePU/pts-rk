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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceCanonicalUse ArithmeticTypedSourceRankedContext ArithmeticTypedSourceContextBudget ArithmeticSourceCommonImages ArithmeticSourceBinderTrip ArithmeticSourceStageUse ArithmeticSourceBinderPass ArithmeticSourceStageSelection.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceCanonicalStep.
Module ArithmeticTypedSourceCanonicalRules.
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

Import ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticSourceStageConstruction.ArithmeticSourceStageConstruction.
Local Abbreviation trip := ArithmeticSourceBinderTrip.trip.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in get X].

Import ArithmeticTypedSourceCanonicalStep.ArithmeticTypedSourceCanonicalStep.
Definition opened G e a b c y s u v w p (T:trip G e a b s u v w) (M:ArithmeticSourceTreeInduction.certificate G e)
 (X:derives G (source_fields e c s p)) (YS:derives G (Le y s)) (YC:derives G (Le y c))
 (H:derives G (covered e y (tj (p 0) (p 2) (p 3) (sort (p 4))))):
 derives G (bundle (e 0) (e 1) (at_model b) c (cj (p 1) (ext (p 2) (p 3)))).
Proof.
 pose proof (ArithmeticTypedSourceCanonicalUse.window G e y _ a u H (ArithmeticSourceBinderTrip.segment T) (ArithmeticSourceBinderTrip.first T) (and_left _ _ _ (ArithmeticSourceBinderTrip.domain_paid T))) as W0.
 assert (L:derives G (Le (Add (index a) y) (index u))) by (rewrite (ArithmeticSourceBinderTrip.domain_at T);apply ArithmeticAdditionOrder.right_monotone;exact YS).
 pose proof (W0 L) as PF.
 eapply (ArithmeticTypedSourceCanonicalUse.open_prefix G _ _ _ y type_case (p 0) (p 2) (pair_term (p 3) (sort (p 4))) _ PF).
 intros J f n D m NV RS;rewrite bundle_rename,at_model_rename;unfold cj,ext;rewrite ArithmeticArgumentPruning.unary_rename,pair_rename,binary_rename.
 pose proof (m _ M) as MM;rewrite model_rename in MM. pose proof (m _ X) as XX;rewrite source_fields_rename in XX.
 pose proof (ArithmeticSourceBinderTrip.act _ _ _ _ _ _ _ _ _ _ m T) as TT.
 eapply (run TT (rename_term f c) (rename_term f y) D (acted f p));[exact MM|exact XX|exact (m _ YC)|].
 rewrite at_model_rename in RS;eapply reindex;[eapply ArithmeticNaturalFunctionality.natural_unique;[exact MM|exact NV|eapply and_left;eapply and_right;exact XX]|exact RS].
Defined.
Definition on_window G e a b c y s p (M:ArithmeticSourceTreeInduction.certificate G e) (R:derives G (room e))
 (SG:derives G (supplied e)) (FA:derives G (begins e a)) (EB:derives G (ends e b)) (LF:derives G (Le (Add (index a) c) (index b)))
 (CAP:derives G (Le (Add (Add s s) (numeral 4096)) c)) (X:derives G (source_fields e c s p))
 (YS:derives G (Le y s)) (YC:derives G (Le y c)) (H:derives G (covered e y (tj (p 0) (p 2) (p 3) (sort (p 4))))):
 derives G (bundle (e 0) (e 1) (at_model b) c (cj (p 1) (ext (p 2) (p 3)))).
Proof.
 assert (GR:derives G (ArithmeticSourceBinderLayout.grant e a b s)) by (unfold ArithmeticSourceBinderLayout.grant;repeat (apply and_intro;[assumption|]);apply and_intro;[eapply ArithmeticSourceBinderSchedule.fits;[exact CAP|exact LF]|apply eq_reflexivity]).
 eapply ArithmeticSourceBinderTrip.open_trip;[exact GR|];intros J f u v w m T;rewrite bundle_rename,at_model_rename;unfold cj,ext;rewrite ArithmeticArgumentPruning.unary_rename,pair_rename,binary_rename.
 pose proof (m _ M) as MM;rewrite model_rename in MM. pose proof (m _ X) as XX;rewrite source_fields_rename in XX.
 pose proof (m _ H) as HH;rewrite covered_rename,ArithmeticTypedSourceTreeViews.tj_rename in HH;unfold sort in HH;rewrite ArithmeticArgumentPruning.unary_rename in HH.
 eapply (opened _ _ _ _ _ _ _ _ _ _ (acted f p) T);[exact MM|exact XX|exact (m _ YS)|exact (m _ YC)|exact HH].
Defined.
Definition full G e c y s p (M:ArithmeticSourceTreeInduction.certificate G e) (R:derives G (room e))
 (CAP:derives G (Le (Add (Add s s) (numeral 4096)) c)) (X:derives G (source_fields e c s p))
 (YS:derives G (Le y s)) (YC:derives G (Le y c)) (H:derives G (covered e y (tj (p 0) (p 2) (p 3) (sort (p 4))))):
 derives G (covered e c (cj (p 1) (ext (p 2) (p 3)))).
Proof.
 apply close;intros J f a m FB L ST;unfold cj,ext;rewrite ArithmeticArgumentPruning.unary_rename,pair_rename,binary_rename.
 pose proof (m _ M) as MM;rewrite model_rename in MM. pose proof (m _ R) as RR;rewrite room_rename in RR.
 pose proof (m _ CAP) as CC;cbn [rename_formula rename_term] in CC;rewrite ArithmeticCallSyntax.numeral_rename in CC.
 pose proof (m _ X) as XX;rewrite source_fields_rename in XX.
 pose proof (m _ H) as HH;rewrite covered_rename,ArithmeticTypedSourceTreeViews.tj_rename in HH;unfold sort in HH;rewrite ArithmeticArgumentPruning.unary_rename in HH.
 eapply (on_window J (acted f e) (ArithmeticSourceLocations.prior a) (later a) _ _ _ (acted f p));[exact MM|exact RR|eapply and_left;exact ST|eapply input_at;[exact ST|exact FB|exact L]|eapply output_at;[exact ST|exact FB]|exact L|exact CC|exact XX|exact (m _ YS)|exact (m _ YC)|exact HH].
Defined.
Definition value_fields e c (p:nat->term):=And (source e c (cj (p 1) (ext (p 2) (p 3))))
 (And (fact (e 1) (Succ (e 0)) Natural [p 0;p 5]) (And (fact (e 1) (Succ (e 0)) Natural [p 1;Succ (p 5)])
 (And (fact (e 1) (Succ (e 0)) Natural [p 4;p 6]) (Le (p 4) c)))).
Lemma value_fields_rename e c p f:rename_formula f (value_fields e c p)=value_fields (acted f e) (rename_term f c) (acted f p).
Proof. unfold value_fields;cbn [rename_formula rename_term];rewrite source_rename,!fact_rename;unfold cj,ext;rewrite !ArithmeticArgumentPruning.unary_rename,!pair_rename,!binary_rename;reflexivity. Qed.
Definition step G e c s p (M:ArithmeticSourceTreeInduction.certificate G e) (R:derives G (room e))
 (CAP:derives G (Le (Add (Add s s) (numeral 4096)) c)) (SC:derives G (Le s c))
 (X:derives G (value_fields e c p))
 (H:derives G (ArithmeticSourcePremiseInduction.child template e s (tj (p 0) (p 2) (p 3) (sort (p 4))))):
 derives G (result template e c (cj (p 1) (ext (p 2) (p 3)))).
Proof.
 rewrite ArithmeticTypedSourceCanonicalSyntax.exact_template;apply imp_intro.
 eapply (ArithmeticTypedSourceCanonicalUse.child _ e c s);[apply here|apply under;exact SC|apply under;exact H|].
 intros J f y m Y HY OLD;rewrite covered_rename;unfold cj,ext;rewrite ArithmeticArgumentPruning.unary_rename,pair_rename,binary_rename.
 pose proof (m _ (under _ _ _ M)) as MM;rewrite model_rename in MM. pose proof (m _ (under _ _ _ R)) as RR;rewrite room_rename in RR.
 pose proof (m _ (under _ _ _ CAP)) as CC;cbn [rename_formula rename_term] in CC;rewrite ArithmeticCallSyntax.numeral_rename in CC.
 pose proof (m _ (under _ _ _ X)) as XX;rewrite value_fields_rename in XX.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename in HY,OLD;unfold sort in HY,OLD;rewrite ArithmeticArgumentPruning.unary_rename in HY,OLD.
 eapply (full J (acted f e) (rename_term f c) y (rename_term f s) (acted f p));[exact MM|exact RR|exact CC| |apply forget_successor;exact Y|eapply transitive;[apply forget_successor;exact Y|exact (m _ (under _ _ _ SC))]|exact HY].
 unfold source_fields;repeat (apply and_intro;[get XX|]);apply and_intro;[do 4 eapply and_right;exact XX|exact OLD].
Defined.
Definition observations i:=nth i [Var 0;Var 3;Var 1;Var 4;Var 5;Var 2;Var 6] Zero.
Local Ltac via_child k l:=
 let G:=fresh "G" in let e:=fresh "e" in let c:=fresh "c" in let cs:=fresh "cs" in let E:=fresh "E" in let J:=fresh "J" in let K:=fresh "K" in
 intros G e c cs _ _ E J _ _ _ K;
 let p:=lazymatch l with wf_case=>constr:(Zero)|_=>open_constr:(_) end in
 eapply (ArithmeticTypedSourceCanonicalUse.inherit G e c cs k l (Var 0) (Var 1) _ p);[exact J|eapply ArithmeticSourceTreeInduction.children_below;exact E|eapply and_left;exact K].
Definition ambient:=room Var.
Lemma ambient_subst e:subst_formula e ambient=room e.
Proof. unfold ambient,room,ArithmeticSourceModelWitnesses.limit;cbn [subst_formula];rewrite ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Definition cases:ArithmeticSourceTreeInduction.rule_cases template ambient.
Proof.
 unfold ArithmeticSourceTreeInduction.rule_cases;cbn [ArithmeticCheckerRules.rules ArithmeticSourceTreeInduction.cases_for].
 split;[intros G e c cs _ M _ J _ _ _ _;exact (ArithmeticTypedSourceCanonicalUse.empty G e c M J)|].
 split;[|].
 - intros G e c s AM M E J CT TZ P K;eapply (step G e c s observations);[exact M|unfold ArithmeticSourceTreeInduction.assumptions in AM;rewrite ambient_subst in AM;exact AM| |eapply ArithmeticSourceTreeInduction.children_below;exact E| |eapply and_left;exact K].
   + eapply ArithmeticSourceBinderSchedule.capacity;[exact E|apply ArithmeticPairDeductions.tag_bound].
   + unfold value_fields;apply and_intro;[exact J|];cbn [observations nth].
     apply and_intro;[eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_extend Natural [Var 0;Var 2] 0);[cbn;lia|reflexivity|exact P]|].
     apply and_intro;[eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_extend Natural [Var 3;Succ (Var 2)] 4);[cbn;lia|reflexivity|exact P]|].
     apply and_intro;[eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_extend Natural [Var 5;Var 6] 3);[cbn;lia|reflexivity|exact P]|].
     eapply right_equality;[exact E|];eapply transitive;[|apply forget_successor,ArithmeticPairDeductions.right_bound];eapply transitive;[|apply forget_successor,ArithmeticPairDeductions.left_bound];eapply transitive;[|apply forget_successor,ArithmeticPairDeductions.right_bound].
     apply forget_successor;exact (ArithmeticTypedSourceGradeOrigins.code_field [Var 0;Var 1;Var 4;Var 5] 3 G ltac:(cbn;lia)).
 - do 2 (split;[via_child type_case wf_case|]);do 4 (split;[via_child type_case type_case|]);split;[via_child equal_case type_case|].
   do 2 (split;[via_child equal_case equal_case|]);split;[via_child equal_case type_case|].
   do 4 (split;[via_child equal_case equal_case|]);exact tt.
Defined.
Theorem reconstruct G e c j a b (M:ArithmeticSourceTreeInduction.certificate G e) (AM:derives G (room e))
 (J:derives G (source e c j)) (PR:derives G (eligible e c)) (SG:derives G (supplied e)) (FA:derives G (begins e a)) (EB:derives G (ends e b))
 (L:derives G (Le (Add (index a) c) (index b))):derives G (bundle (e 0) (e 1) (at_model b) c j).
Proof. eapply ArithmeticTypedSourceCanonicalUse.window;[|exact SG|exact FA|exact EB|exact L].
 eapply ArithmeticTypedSourceCanonicalUse.from_result;[exact (ArithmeticSourceTreeInduction.tree G template ambient e c j bounded_template cases ltac:(unfold ArithmeticSourceTreeInduction.assumptions;rewrite ambient_subst;exact AM) M J)|exact PR].
Qed.
End ArithmeticTypedSourceCanonicalRules.
Print Assumptions ArithmeticTypedSourceCanonicalRules.reconstruct.
