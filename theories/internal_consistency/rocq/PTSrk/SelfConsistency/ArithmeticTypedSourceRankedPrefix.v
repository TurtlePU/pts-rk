(** Source prefixes with a uniform upper bound on the original grade code for every declaration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSortRule ArithmeticTypingLocalConstructors ArithmeticNormalConstructors ArithmeticReadbackConstructors ArithmeticNumericConstructors ArithmeticNormalEnvironmentBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceProductGrade.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLambda ArithmeticNormalLookupValues ArithmeticNaturalHeadRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticReadbackScopeSyntax ArithmeticModelCarrier ArithmeticTypedSourcePrefix ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads ArithmeticTypingShiftWitnesses ArithmeticTypingShift ArithmeticTypingShiftTransport ArithmeticInsertionConstructors ArithmeticShiftOutputSyntax ArithmeticLookupConstructors ArithmeticRelativeModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceWeakening ArithmeticLookupViews ArithmeticScopeSerialization ArithmeticContextSerialization ArithmeticSerializationBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePrefixExtension ArithmeticContextInsertionBounds ArithmeticContextInsertionCarrier ArithmeticInsertionScopeSteps ArithmeticLookupShiftCarrier ArithmeticSubstitutionTransportCarrier ArithmeticReadbackShiftCarrier ArithmeticTypingShiftAllModels ArithmeticTypingShiftModelLimits ArithmeticTypingShiftModelSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTransfer ArithmeticTypedSourcePrefixStage.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextExtension ArithmeticTermTowerBounds ArithmeticTypingShiftModelHeights ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTowerFixedIteration ArithmeticTowerRowSyntax ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceImagePrefix ArithmeticTypedSourceImages ArithmeticTypedSourceContextBudget.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceCanonicalGrade ArithmeticTypedSourceImageContext ArithmeticTypedSourceApplicationCases ArithmeticTypedSourcePrefixAgreement.
Module ArithmeticTypedSourceRankedPrefix.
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
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.

Import ArithmeticTypedSourcePrefix.ArithmeticTypedSourcePrefix.
Import ArithmeticTypedSourceWeakening.ArithmeticTypedSourceWeakening.

Import ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax.

Import ArithmeticTypedSourceImages.ArithmeticTypedSourceImages ArithmeticTypedSourceImagePrefix.ArithmeticTypedSourceImagePrefix.
Import ArithmeticTypedSourcePrefixExtension.ArithmeticTypedSourcePrefixExtension.
Import ArithmeticTypedSourceImagePrefix.ArithmeticTypedSourceImagePrefix.
Definition declaration K P n D i A U d j g v:=And (ArithmeticTypedSourceImagePrefix.declaration P n D i A U d j g v) (Le g K).
Definition selected K P n D i A:=ArithmeticBoundedQuantifierBlocks.exists_block 5 (bound P)
 (declaration (up 5 K) (up_parameters 5 P) (up 5 n) (up 5 D) (up 5 i) (up 5 A) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition maps K W R P n C D i A:=Imp (fact R (Succ W) Lookup [C;i;A]) (selected K P n D i A).
Definition prefix K W R P n C D:=And (wf P n D) (ArithmeticBoundedQuantifierBlocks.alls 2 W
 (maps (up 2 K) (up 2 W) (up 2 R) (up_parameters 2 P) (up 2 n) (up 2 C) (up 2 D) (Var 1) (Var 0))).
Lemma declaration_rename K P n D i A U d j g v f : rename_formula f (declaration K P n D i A U d j g v)=declaration (rename_term f K) (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f i) (rename_term f A) (rename_term f U) (rename_term f d) (rename_term f j) (rename_term f g) (rename_term f v).
Proof. unfold declaration;cbn [rename_formula];rewrite ArithmeticTypedSourceImagePrefix.declaration_rename;reflexivity. Qed.
Lemma declaration_subst K P n D i A U d j g v f : subst_formula f (declaration K P n D i A U d j g v)=declaration (subst_term f K) (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f i) (subst_term f A) (subst_term f U) (subst_term f d) (subst_term f j) (subst_term f g) (subst_term f v).
Proof. unfold declaration;cbn [subst_formula];rewrite ArithmeticTypedSourceImagePrefix.declaration_subst;reflexivity. Qed.
Lemma selected_rename K P n D i A f : rename_formula f (selected K P n D i A)=selected (rename_term f K) (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f i) (rename_term f A).
Proof. unfold selected;rewrite block_rename,declaration_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma selected_subst K P n D i A f : subst_formula f (selected K P n D i A)=selected (subst_term f K) (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f i) (subst_term f A).
Proof. unfold selected;rewrite ArithmeticGroundHornSyntax.block_subst,declaration_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma maps_rename K W R P n C D i A f : rename_formula f (maps K W R P n C D i A)=maps (rename_term f K) (rename_term f W) (rename_term f R) (rename_parameters f P) (rename_term f n) (rename_term f C) (rename_term f D) (rename_term f i) (rename_term f A).
Proof. unfold maps;cbn [rename_formula];rewrite fact_rename,selected_rename;reflexivity. Qed.
Lemma maps_subst K W R P n C D i A f : subst_formula f (maps K W R P n C D i A)=maps (subst_term f K) (subst_term f W) (subst_term f R) (subst_parameters f P) (subst_term f n) (subst_term f C) (subst_term f D) (subst_term f i) (subst_term f A).
Proof. unfold maps;cbn [subst_formula];rewrite fact_subst,selected_subst;reflexivity. Qed.
Lemma prefix_rename K W R P n C D f : rename_formula f (prefix K W R P n C D)=prefix (rename_term f K) (rename_term f W) (rename_term f R) (rename_parameters f P) (rename_term f n) (rename_term f C) (rename_term f D).
Proof. unfold prefix,wf;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.fact_rename,ArithmeticBoundedClauseSyntax.all_block_rename,maps_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma prefix_subst K W R P n C D f : subst_formula f (prefix K W R P n C D)=prefix (subst_term f K) (subst_term f W) (subst_term f R) (subst_parameters f P) (subst_term f n) (subst_term f C) (subst_term f D).
Proof. unfold prefix,wf,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite fact_subst,ArithmeticUniversalBlocks.block_subst,maps_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.

Lemma prefix_bounded K W R P n C D : bounded (prefix K W R P n C D).
Proof. apply bounded_and;[apply ArithmeticNormalizedFacts.fact_bounded|].
 apply alls_bounded,bounded_imp;[apply fact_bounded|apply exists_bounded].
 unfold declaration,ArithmeticTypedSourceImagePrefix.declaration,image,nat_value,read,lookup,normal,typing;repeat first [apply fact_bounded|apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_and|constructor].
Qed.
Definition select_at G K W R P n C D i A (H:derives G (prefix K W R P n C D))
 (LK:derives G (fact R (Succ W) Lookup [C;i;A])) : derives G (selected K P n D i A).
Proof.
 pose proof (and_right _ _ _ H) as HM.
 assert (B:forall z,z<2->derives G (Le (match z with 0=>A|_=>i end) W)).
 { intros [|[|z]] Hz;try lia;apply reflects;[exact (field_bound _ _ _ _ _ 2 LK)|exact (field_bound _ _ _ _ _ 1 LK)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G W _ _ B HM) as J. rewrite maps_subst,parameters_assign,!assign_up in J;exact (imp_elim _ _ _ J LK).
Defined.
Definition introduce G K P n D i A U d j g v (KG:derives G (Le g K)) (L:derives G (lookup P D i U))
 (N:derives G (nat_value P g v)) (H:derives G (image P n D A (sort g) U d j)): derives G (selected K P n D i A).
Proof.
 pose proof (reading _ _ _ _ _ _ _ _ _ H) as RD;pose proof (self _ _ _ _ _ _ _ _ _ H) as RJ.
 eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun z=>match z with 0=>v|1=>g|2=>j|3=>d|_=>U end)).
 - intros [|[|[|[|[|z]]]]] Hz;try lia.
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 1 N)|apply extend_left].
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 N)|apply extend_left].
   + exact (read_bound _ _ _ _ _ _ 2 RJ).
   + exact (read_bound _ _ _ _ _ _ 2 RD).
   + exact (read_bound _ _ _ _ _ _ 3 RD).
 - rewrite declaration_subst,parameters_assign,!assign_up;apply and_intro;[apply and_intro;[exact L|apply and_intro;assumption]|exact KG].
Defined.
Definition empty G K W R P (MR:derives G (model W R (Succ W))) (M:derives G (conditions P))
 (Q:derives G (Le (query Wf [Zero;atom GEmpty]) (normal_bound P))):
 derives G (prefix K W R P Zero (atom GEmpty) (atom GEmpty)).
Proof.
 apply and_intro;[eapply ArithmeticTypingLocalConstructors.wf_empty;[exact (normal_model _ _ M)|exact Q]|].
 pose proof (push 2 W G _ MR) as PM;unfold raise in PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
 eapply ArithmeticNormalLookupValues.empty_lookup;[relax PM|apply here].
Defined.

Definition selected_forget G K P n D i A (H:derives G (selected K P n D i A)):derives G (ArithmeticTypedSourceImagePrefix.selected P n D i A).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite ArithmeticTypedSourceImagePrefix.selected_rename.
 eapply ArithmeticTypedSourceImagePrefix.introduce;[do 2 eapply and_left;apply here|eapply and_left;eapply and_right;eapply and_left;apply here|do 2 eapply and_right;eapply and_left;apply here].
Defined.
Definition forget G K W R P n C D (H:derives G (prefix K W R P n C D)):derives G (ArithmeticTypedSourceImagePrefix.prefix W R P n C D).
Proof.
 apply and_intro;[exact (and_left _ _ _ H)|].
 pose proof (ArithmeticBoundedQuantifierBlocks.fresh 2 W G _ (and_right _ _ _ H)) as CF.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply selected_forget;eapply imp_elim;[apply under;exact CF|apply here].
Defined.
Definition selected_up G K J P Q n D i A (M:derives G (includes P Q)) (KJ:derives G (Le K J))
 (H:derives G (selected K P n D i A)):derives G (selected J Q n D i A).
Proof.
 pose proof (push 5 (bound P) G _ M) as PM;unfold raise in PM;rewrite includes_rename in PM.
 pose proof (push 5 (bound P) G _ KJ) as PJ;unfold raise in PJ;cbn [rename_formula] in PJ.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite selected_rename.
 eapply introduce.
 - eapply transitive;[eapply and_right;apply here|relax PJ].
 - eapply (numeric _ _ _ Lookup);[relax PM|do 2 eapply and_left;apply here].
 - eapply (numeric _ _ _ Natural);[relax PM|eapply and_left;eapply and_right;eapply and_left;apply here].
 - eapply image_up;[relax PM|do 2 eapply and_right;eapply and_left;apply here].
Defined.
Definition transport G K J W R P Q n C D (M:derives G (includes P Q)) (KJ:derives G (Le K J))
 (H:derives G (prefix K W R P n C D)):derives G (prefix J W R Q n C D).
Proof.
 apply and_intro;[exact (auxiliary _ _ _ Wf _ M (and_left _ _ _ H))|].
 pose proof (push 2 W G _ M) as PM;unfold raise in PM;rewrite includes_rename in PM.
 pose proof (push 2 W G _ KJ) as PJ;unfold raise in PJ;cbn [rename_formula] in PJ.
 pose proof (ArithmeticBoundedQuantifierBlocks.fresh 2 W G _ (and_right _ _ _ H)) as CF.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply selected_up;[relax PM|relax PJ|eapply imp_elim;[apply under;exact CF|apply here]].
Defined.

Theorem domain G W R P (p w:nat->term) q C E i K
 (M:derives G (conditions P)) (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P (p 0) (p 1) E))
 (PF:derives G (prefix K W R P (p 0) C E))
 (LK:derives G (fact R (Succ W) Lookup [C;i;p 6])):derives G (Le (w 15) K).
Proof.
 pose proof (push 5 (bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 5 (bound P) G _ H) as HH;unfold raise in HH;rewrite ArithmeticTypedSourceApplicationCases.data_rename in HH.
 pose proof (push 5 (bound P) G _ AG) as AA;unfold raise in AA;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename in AA.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (select_at G K W R P (p 0) C E i (p 6) PF LK)].
 unfold raise;cbn [rename_formula].
 eapply transitive;[|eapply and_right;apply here].
 eapply (ArithmeticTypedSourceCanonicalGrade.from_image _ _ (ArithmeticTypedSourceApplicationCases.lifts0 5 p) (ArithmeticTypedSourceApplicationCases.lifts0 5 w));
 [apply under;exact MM|apply under;exact HH|apply under;exact AA|do 2 eapply and_right;eapply and_left;apply here].
Qed.
End ArithmeticTypedSourceRankedPrefix.
Print Assumptions ArithmeticTypedSourceRankedPrefix.transport.
Print Assumptions ArithmeticTypedSourceRankedPrefix.forget.
Print Assumptions ArithmeticTypedSourceRankedPrefix.domain.
