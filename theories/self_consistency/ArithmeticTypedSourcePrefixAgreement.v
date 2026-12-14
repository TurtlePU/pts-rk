(** Two normalized prefixes of one original context give the same lookup
    on every in-scope variable once the original model covers context lookup. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticContextLookupComplete ArithmeticContextLookupModelSyntax ArithmeticLookupFunctionality.
Module ArithmeticTypedSourcePrefixAgreement.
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

Definition row P n D E i A B:=Imp (Le (Succ i) n) (Imp (lookup P D i A) (Imp (lookup P E i B) (Eq A B))).
Definition agree P n D E:=ArithmeticBoundedQuantifierBlocks.alls 3 (syntax_bound P)
 (row (up_parameters 3 P) (up 3 n) (up 3 D) (up 3 E) (Var 2) (Var 1) (Var 0)).
Lemma row_rename P n D E i A B f:rename_formula f (row P n D E i A B)=row (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f i) (rename_term f A) (rename_term f B).
Proof. unfold row;cbn [rename_formula rename_term];rewrite !lookup_rename;reflexivity. Qed.
Lemma row_subst P n D E i A B s:subst_formula s (row P n D E i A B)=row (subst_parameters s P) (subst_term s n) (subst_term s D) (subst_term s E) (subst_term s i) (subst_term s A) (subst_term s B).
Proof. unfold row;cbn [subst_formula subst_term];rewrite !lookup_subst;reflexivity. Qed.
Lemma agree_rename P n D E f:rename_formula f (agree P n D E)=agree (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f E).
Proof. unfold agree;rewrite all_block_rename,row_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma agree_subst P n D E s:subst_formula s (agree P n D E)=agree (subst_parameters s P) (subst_term s n) (subst_term s D) (subst_term s E).
Proof. unfold agree;rewrite ArithmeticUniversalBlocks.block_subst,row_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma agree_bounded P n D E:bounded (agree P n D E).
Proof. unfold agree;apply alls_bounded;unfold row,lookup;repeat first [apply fact_bounded|apply bounded_imp|constructor]. Qed.
Definition use_lookup G P n D E i A B (AG:derives G (agree P n D E)) (I:derives G (Le (Succ i) n))
 (X:derives G (lookup P D i A)) (Y:derives G (lookup P E i B)):derives G (Eq A B).
Proof.
 pose (s:=fun z=>match z with 0=>B|1=>A|_=>i end).
 assert (B0:forall j,j<3->derives G (Le (s j) (syntax_bound P))).
 { intros [|[|[|j]]] L;try lia;apply reflects;first [exact (field_bound _ _ _ _ _ 2 Y)|exact (field_bound _ _ _ _ _ 2 X)|exact (field_bound _ _ _ _ _ 1 X)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 G (syntax_bound P) _ s B0 AG) as K.
 rewrite row_subst,parameters_assign,!assign_up in K;exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ K I) X) Y).
Defined.
Definition selected G P n D i A F (H:derives G (ArithmeticTypedSourceImagePrefix.selected P n D i A))
 (K:forall J f U d j g v,ArithmeticSourceModelWitnesses.extends G J f->
 derives J (ArithmeticTypedSourceImagePrefix.declaration (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f i) (rename_term f A) U d j g v)->
 derives J (rename_formula f F)):derives G F.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;eapply (K _ (fun z=>5+z) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Definition pair_selected G P n D E i a u v (M:derives G (conditions P))
 (L:derives G (ArithmeticTypedSourceImagePrefix.selected P n D i a)) (R:derives G (ArithmeticTypedSourceImagePrefix.selected P n E i a))
 (X:derives G (lookup P D i u)) (Y:derives G (lookup P E i v)):derives G (Eq u v).
Proof.
 apply (selected _ _ _ _ _ _ _ L);intros J f U d j g y move EL.
 pose proof (move _ R) as FR;rewrite ArithmeticTypedSourceImagePrefix.selected_rename in FR.
 apply (selected _ _ _ _ _ _ _ FR);intros Z h V b k l s lift ER.
 pose proof (lift _ EL) as DL;rewrite ArithmeticTypedSourceImagePrefix.declaration_rename in DL.
 pose proof (move _ M) as MM;rewrite conditions_rename in MM;pose proof (lift _ MM) as MX;rewrite conditions_rename in MX.
 pose proof (move _ X) as LX;rewrite lookup_rename in LX;pose proof (lift _ LX) as UX;rewrite lookup_rename in UX.
 pose proof (move _ Y) as LY;rewrite lookup_rename in LY;pose proof (lift _ LY) as UY;rewrite lookup_rename in UY.
 eapply transitivity;[eapply ArithmeticLookupFunctionality.lookup_unique;[exact (original_model _ _ MX)|exact UX|eapply and_left;exact DL]|].
 eapply transitivity;[eapply ArithmeticTypedSourcePackets.unique;[exact MX|eapply ArithmeticTypedSourceImages.reading;do 2 eapply and_right;exact DL|eapply ArithmeticTypedSourceImages.reading;do 2 eapply and_right;exact ER]|].
 eapply ArithmeticLookupFunctionality.lookup_unique;[exact (original_model _ _ MX)|eapply and_left;exact ER|exact UY].
Defined.
Definition known G W R P n C D E i a u v (M:derives G (conditions P))
 (L:derives G (ArithmeticTypedSourceImagePrefix.prefix W R P n C D)) (R0:derives G (ArithmeticTypedSourceImagePrefix.prefix W R P n C E))
 (A:derives G (fact R (Succ W) Lookup [C;i;a])) (X:derives G (lookup P D i u)) (Y:derives G (lookup P E i v)):derives G (Eq u v).
Proof.
 eapply pair_selected;[exact M|eapply ArithmeticTypedSourceImagePrefix.select_at;[exact L|exact A]|
 eapply ArithmeticTypedSourceImagePrefix.select_at;[exact R0|exact A]|exact X|exact Y].
Defined.
Definition scoped G b O W R P n C D E i u v (MO:derives G (model b O (Succ b)))
 (MR:derives G (model W R (Succ W))) (cap:derives G (Le (ArithmeticContextLookupModelSyntax.completion_limit b) W))
 (C0:derives G (fact O (Succ b) Context [n;C])) (I:derives G (Le (Succ i) n))
 (M:derives G (conditions P)) (L:derives G (ArithmeticTypedSourceImagePrefix.prefix W R P n C D)) (R0:derives G (ArithmeticTypedSourceImagePrefix.prefix W R P n C E))
 (X:derives G (lookup P D i u)) (Y:derives G (lookup P E i v)):derives G (Eq u v).
Proof.
 pose proof (renaming _ _ S M) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S L) as PL;rewrite ArithmeticTypedSourceImagePrefix.prefix_rename in PL.
 pose proof (renaming _ _ S R0) as PR;rewrite ArithmeticTypedSourceImagePrefix.prefix_rename in PR.
 pose proof (renaming _ _ S X) as PX;rewrite lookup_rename in PX;pose proof (renaming _ _ S Y) as PY;rewrite lookup_rename in PY.
 eapply ex_elim;[exact (ArithmeticContextLookupComplete.complete _ _ _ _ _ _ _ _ MO MR cap C0 I)|].
 eapply known;[apply under;exact PM|apply under;exact PL|apply under;exact PR|eapply and_right;apply here|apply under;exact PX|apply under;exact PY].
Defined.
Theorem from_prefixes G b O W R P n C D E (MO:derives G (model b O (Succ b)))
 (MR:derives G (model W R (Succ W))) (cap:derives G (Le (ArithmeticContextLookupModelSyntax.completion_limit b) W))
 (C0:derives G (fact O (Succ b) Context [n;C])) (M:derives G (conditions P))
 (L:derives G (ArithmeticTypedSourceImagePrefix.prefix W R P n C D)) (R0:derives G (ArithmeticTypedSourceImagePrefix.prefix W R P n C E)):
 derives G (agree P n D E).
Proof.
 pose proof (push 3 (syntax_bound P) G _ MO) as P0;unfold raise in P0;rewrite model_rename in P0.
 pose proof (push 3 (syntax_bound P) G _ MR) as P1;unfold raise in P1;rewrite model_rename in P1.
 pose proof (push 3 (syntax_bound P) G _ cap) as P2;unfold raise in P2;cbn [rename_formula] in P2;rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename in P2.
 pose proof (push 3 (syntax_bound P) G _ C0) as P3;unfold raise in P3;rewrite fact_rename in P3.
 pose proof (push 3 (syntax_bound P) G _ M) as MP;unfold raise in MP;rewrite conditions_rename in MP.
 pose proof (push 3 (syntax_bound P) G _ L) as XL;unfold raise in XL;rewrite ArithmeticTypedSourceImagePrefix.prefix_rename in XL.
 pose proof (push 3 (syntax_bound P) G _ R0) as XR;unfold raise in XR;rewrite ArithmeticTypedSourceImagePrefix.prefix_rename in XR.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 eapply (scoped _ _ _ _ _ (up_parameters 3 P));[do 3 apply under;exact P0|do 3 apply under;exact P1|do 3 apply under;exact P2|do 3 apply under;exact P3|do 2 apply under;apply here|
 do 3 apply under;exact MP|do 3 apply under;exact XL|do 3 apply under;exact XR|apply under,here|apply here].
Defined.
End ArithmeticTypedSourcePrefixAgreement.
Print Assumptions ArithmeticTypedSourcePrefixAgreement.from_prefixes.
