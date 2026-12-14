(** Transfer complete typed normalization packets and prefix lookup witnesses between genuine finite table pairs. *)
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
Module ArithmeticTypedSourceTransfer.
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
Definition models P:=And (model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P)))
 (ArithmeticNormalizedFacts.model (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))).
Definition includes P Q:=And (models P) (And (models Q)
 (And (Le (syntax_bound P) (syntax_bound Q)) (Le (normal_bound P) (normal_bound Q)))).
Lemma models_rename P f : rename_formula f (models P)=models (rename_parameters f P).
Proof. unfold models;cbn [rename_formula];rewrite model_rename,ArithmeticNormalizedFacts.model_rename;reflexivity. Qed.
Lemma includes_rename P Q f : rename_formula f (includes P Q)=includes (rename_parameters f P) (rename_parameters f Q).
Proof. unfold includes;cbn [rename_formula];rewrite !models_rename;reflexivity. Qed.
Definition joint G P (M:derives G (conditions P)):derives G (models P).
Proof. apply and_intro;[exact (original_model _ _ M)|exact (normal_model _ _ M)]. Defined.
Definition numeric G P Q op xs (M:derives G (includes P Q))
 (H:derives G (fact (syntax_table P) (Succ (syntax_bound P)) op xs)):
 derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) op xs).
Proof. eapply ArithmeticModelCarrier.original_fact;
 [eapply and_left;do 2 eapply and_right;exact M|do 2 eapply and_left;exact M|do 2 eapply and_left;eapply and_right;exact M|exact H]. Defined.
Definition auxiliary G P Q op xs (M:derives G (includes P Q))
 (H:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) op xs)):
 derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) op xs).
Proof. eapply ArithmeticRelativeModelCarrier.two_model_fact;
 [do 3 eapply and_right;exact M|eapply and_left;do 2 eapply and_right;exact M|
 do 2 eapply and_left;exact M|do 2 eapply and_left;eapply and_right;exact M|
 eapply and_right;eapply and_left;exact M|eapply and_right;eapply and_left;eapply and_right;exact M|exact H]. Defined.
Definition body_up G P Q n D t T u d j (M:derives G (includes P Q))
 (H:derives G (body P n D t T u d j)):derives G (body Q n D t T u d j).
Proof.
 apply and_intro;[exact (auxiliary _ _ _ Typing _ M (raw_typed _ _ _ _ _ _ _ _ _ H))|apply and_intro].
 - exact (auxiliary _ _ _ ReadN _ M (raw_read _ _ _ _ _ _ _ _ _ H)).
 - apply and_intro;[exact (auxiliary _ _ _ Typing _ M (normal_typed _ _ _ _ _ _ _ _ _ H))|apply and_intro].
   + exact (auxiliary _ _ _ Normal _ M (normal_value _ _ _ _ _ _ _ _ _ H)).
   + exact (auxiliary _ _ _ ReadN _ M (self_read _ _ _ _ _ _ _ _ _ H)).
Defined.
Definition point_up G P Q n D t A u T d j e k g v (M:derives G (includes P Q))
 (H:derives G (point P n D t A u T d j e k g v)):derives G (point Q n D t A u T d j e k g v).
Proof. apply and_intro;[exact (numeric _ _ _ Natural _ M (and_left _ _ _ H))|apply and_intro];
 eapply body_up;[exact M|eapply subject;exact H|exact M|eapply classifier;exact H]. Defined.
Definition packet_up G P Q n D t A (M:derives G (includes P Q))
 (H:derives G (packet P n D t A)):derives G (packet Q n D t A).
Proof.
 pose proof (push 8 (bound P) G _ M) as PM;unfold raise in PM;rewrite includes_rename in PM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite packet_rename.
 eapply pack;eapply point_up;[relax PM|apply here].
Defined.
Definition selected_up G P Q n D i A (M:derives G (includes P Q))
 (H:derives G (selected P n D i A)):derives G (selected Q n D i A).
Proof.
 pose proof (push 5 (bound P) G _ M) as PM;unfold raise in PM;rewrite includes_rename in PM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite selected_rename.
 eapply ArithmeticTypedSourcePrefix.introduce.
 - eapply (numeric _ _ _ Lookup);[relax PM|eapply and_left;apply here].
 - eapply (numeric _ _ _ Natural);[relax PM|eapply and_left;eapply and_right;apply here].
 - eapply body_up;[relax PM|do 2 eapply and_right;apply here].
Defined.
Definition prefix_up G W R P Q n C D (M:derives G (includes P Q))
 (H:derives G (prefix W R P n C D)):derives G (prefix W R Q n C D).
Proof.
 apply and_intro;[exact (auxiliary _ _ _ Wf _ M (and_left _ _ _ H))|].
 pose proof (push 2 W G _ M) as PM;unfold raise in PM;rewrite includes_rename in PM.
 pose proof (ArithmeticBoundedQuantifierBlocks.fresh 2 W G _ (and_right _ _ _ H)) as CF.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply selected_up;[relax PM|eapply imp_elim;[apply under;exact CF|apply here]].
Defined.
End ArithmeticTypedSourceTransfer.
Print Assumptions ArithmeticTypedSourceTransfer.prefix_up.
Print Assumptions ArithmeticTypedSourceTransfer.packet_up.
