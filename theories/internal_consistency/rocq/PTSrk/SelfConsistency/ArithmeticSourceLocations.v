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
Module ArithmeticSourceLocations.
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

Record location:=Location {index:term;digit:term;seed:term;raw:term;normal:term;worker:term;entry:term}.
Definition fields s:=[index s;digit s;seed s;raw s;normal s;worker s;entry s].
Definition at_model s:=ArithmeticTypedModelSyntax.instance (seed s) (raw s) (normal s) (worker s) (entry s).
Definition moved (f:nat->nat) s:=Location (rename_term f (index s)) (rename_term f (digit s)) (rename_term f (seed s))
 (rename_term f (raw s)) (rename_term f (normal s)) (rename_term f (worker s)) (rename_term f (entry s)).
Definition prior (a:nat->term):=Location (a 0) (a 2) (a 4) (a 5) (a 6) (a 7) (a 8).
Definition later (a:nat->term):=Location (a 1) (a 3) (a 9) (a 10) (a 11) (a 12) (a 13).
Definition view s t n D z:=nth z (ArithmeticSourceBottomObservation.witness_list (index s) (index t) (digit s) (digit t) (seed s) (raw s) (normal s) (worker s) (entry s)
 (seed t) (raw t) (normal t) (worker t) (entry t) n D) Zero.
Definition supplied (e:nat->term):=ArithmeticTowerSyntax.segment (e 3) (e 4) (e 5) (e 6).
Definition observed (e:nat->term) s:=formulas [Le (index s) (e 3);ArithmeticBoundedDigits.digitF (e 6) (e 5) (index s) (digit s);
 conditions (at_model s);ArithmeticTypedSourceLeafPackets.fits (e 2) (fields s)].
Definition begins (e:nat->term) s:=And (observed e s) (formulas [Le (e 0) (digit s);Le (syntax_bound (at_model s)) (digit s);Le (normal_bound (at_model s)) (digit s)]).
Definition ends e s:=And (observed e s) (Le (digit s) (seed s)).
Lemma at_model_rename s f:rename_parameters f (at_model s)=at_model (moved f s).
Proof. apply ArithmeticTypedModelSyntax.instance_rename. Qed.
Lemma observed_rename e s f:rename_formula f (observed e s)=observed (acted f e) (moved f s).
Proof. unfold observed;cbn [formulas rename_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,conditions_rename,at_model_rename,ArithmeticTypedSourceLambda.fits_rename;reflexivity. Qed.
Lemma supplied_rename e f:rename_formula f (supplied e)=supplied (acted f e).
Proof. apply ArithmeticTowerRowSyntax.segment_rename. Qed.
Lemma begins_rename e s f:rename_formula f (begins e s)=begins (acted f e) (moved f s).
Proof. unfold begins;cbn [formulas rename_formula];rewrite observed_rename;unfold at_model,ArithmeticTypedModelSyntax.instance;cbn [syntax_bound normal_bound moved seed];rewrite ArithmeticTypedModelSyntax.syntax_limit_rename,ArithmeticTypedModelSyntax.normal_limit_rename;reflexivity. Qed.
Lemma ends_rename e s f:rename_formula f (ends e s)=ends (acted f e) (moved f s).
Proof. unfold ends;cbn [rename_formula];rewrite observed_rename;reflexivity. Qed.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition conditions_at G e s (H:derives G (observed e s)):derives G (conditions (at_model s)).
Proof. get H. Defined.
Definition input_at G e a c (H:derives G (ArithmeticSourcePacketWindow.stage e a)) (B:ArithmeticSourcePacketAccess.bound_fields G e a)
 (L:derives G (Le (Add (a 0) c) (a 1))):derives G (begins e (prior a)).
Proof.
 assert (D:derives G (Le (a 0) (e 3))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|];eapply transitive;[exact L|get H]).
 apply and_intro.
 - unfold observed,fields;cbn [prior index digit seed raw normal worker entry formulas ArithmeticTypedSourceLeafPackets.fits].
   repeat (apply and_intro;[first [exact D|get H|exact (ArithmeticSourceWindowBudget.first_model _ _ _ H)|apply B;lia|
    repeat (apply and_intro;[apply B;lia|]);apply eq_reflexivity]|]);apply eq_reflexivity.
 - unfold prior;repeat (apply and_intro;[get H|]);apply eq_reflexivity.
Defined.
Definition output_at G e a (H:derives G (ArithmeticSourcePacketWindow.stage e a)) (B:ArithmeticSourcePacketAccess.bound_fields G e a):derives G (ends e (later a)).
Proof.
 apply and_intro;[|exact (ArithmeticSourceWindowBudget.output_bound _ _ _ H)].
 unfold observed,fields;cbn [later index digit seed raw normal worker entry formulas ArithmeticTypedSourceLeafPackets.fits].
 repeat (apply and_intro;[first [get H|exact (ArithmeticSourceWindowBudget.last_model _ _ _ H)|repeat (apply and_intro;[apply B;lia|]);apply eq_reflexivity]|]);apply eq_reflexivity.
Defined.
Definition observed_model G e a s n D (B:derives G (begins e a)) (E:derives G (ends e s)) (H:derives G (supplied e)):
 derives G (ArithmeticSourcePacketWindow.stage e (view a s n D)).
Proof.
 pose proof (and_left _ _ _ B) as BX;pose proof (and_right _ _ _ B) as BL;pose proof (and_left _ _ _ E) as EX.
 unfold ArithmeticSourcePacketWindow.stage;repeat (apply and_intro;[first [exact H|get EX|get BX|get BL|exact (and_right _ _ _ E)]|]);get EX.
Defined.
Definition field_bounds G e a s n D (B:derives G (observed e a)) (E:derives G (observed e s)) (N:derives G (Le n (e 2))) (C:derives G (Le D (e 2))):
 ArithmeticSourcePacketAccess.bound_fields G e (view a s n D).
Proof.
 assert (X:derives G (ArithmeticTypedSourceLeafPackets.fits (e 2) (fields a))) by (get B);assert (Y:derives G (ArithmeticTypedSourceLeafPackets.fits (e 2) (fields s))) by (get E).
 intros i L;unfold view,ArithmeticSourceBottomObservation.witness_list;do 21 (destruct i as [|i];[first [exact N|exact C|get X|get Y|apply ArithmeticOrderDeductions.zero]|]);lia.
Defined.
Definition infer G b e a s z C t u T d n D (H:derives G (child ArithmeticSourcePacketWindow.template e d (ArithmeticSourcePacketAccess.claim b z C t u T)))
 (Sg:derives G (supplied e)) (B:derives G (begins e a)) (E:derives G (ends e s)) (L:derives G (Le (Add (index a) d) (index s)))
 (PX:derives G (And (fact (e 1) (Succ (e 0)) Natural [z;n]) (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model a) n C D)))
 (NB:derives G (Le n (e 2))) (DB:derives G (Le D (e 2))):
 derives G (ArithmeticSourcePacketAccess.value b (at_model s) n D t u T).
Proof.
 eapply (ArithmeticSourceJudgmentFields.request G b e (view a s n D) d z C t u T);[exact H|apply field_bounds;[eapply and_left;exact B|eapply and_left;exact E|exact NB|exact DB]|
 exact L|exact (observed_model _ _ _ _ _ _ B E Sg)|exact PX].
Defined.
End ArithmeticSourceLocations.
Print Assumptions ArithmeticSourceLocations.infer.
