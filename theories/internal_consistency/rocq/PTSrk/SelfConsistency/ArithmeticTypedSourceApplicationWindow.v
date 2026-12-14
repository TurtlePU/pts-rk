(** Both premises of an application are observed on the same prefix and interval.
    One intermediate model suffices, leaving the rest of the interval for its worker. *)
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
Module ArithmeticTypedSourceApplicationWindow.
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
Definition fields (n D f f2 u u2 A B:term) (i:nat):term:=match i with 0=>n|1=>D|2=>f|3=>f2|4=>u|5=>u2|6=>A|_=>B end.
Definition child_end i d:=Add i d.
Definition capacity G r d c i end_index (P:derives G (Le (Add d (ArithmeticTypedSourceApplicationReserve.reserve r d)) c)) (W0:derives G (Le (Add i c) end_index)):
 derives G (Le (Add (child_end i d) (ArithmeticTypedSourceApplicationReserve.reserve r d)) end_index).
Proof. eapply transitive;[|exact W0];unfold child_end;eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|apply ArithmeticAdditionOrder.right_monotone;exact P]. Defined.
Definition source_room G e (A:ArithmeticSourceTreeInduction.assumptions G ArithmeticSourceBottomObservation.ambient e):derives G (ArithmeticSourceStageConstruction.room e).
Proof. unfold ArithmeticSourceTreeInduction.assumptions,ArithmeticSourceBottomObservation.ambient in A;cbn [subst_formula subst_term] in A.
 unfold ArithmeticSourceModelWitnesses.limit in A;rewrite ArithmeticTermTowerBounds.iterate_subst in A.
 eapply right_equality;[apply symmetry;exact A|apply reflexive].
Defined.
Definition equality_up G P Q n D t u A (IN:derives G (ArithmeticTypedSourceTransfer.includes P Q)) (X:derives G (ArithmeticSourceEqualityPackets.equality P n D t u A)):derives G (ArithmeticSourceEqualityPackets.equality Q n D t u A).
Proof.
 pose proof (push 10 (bound P) G _ IN) as PI;unfold raise in PI;rewrite ArithmeticTypedSourceTransfer.includes_rename in PI.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact X];unfold raise;rewrite ArithmeticSourceEqualityPackets.equality_rename.
 eapply (ArithmeticSourceEqualityPackets.pack _ _ _ _ _ _ _ Var);apply and_intro;[eapply ArithmeticTypedSourceImageContext.point_up;[apply under;exact PI|eapply and_left;apply here]|
 eapply ArithmeticTypedSourceImages.image_up;[apply under;exact PI|eapply and_right;apply here]].
Defined.
Definition model_frame src H0 P Q W0:=And (ArithmeticTypedSingleSetup.conditions H0) (And (ArithmeticTypedSourceWorkerTransfer.extension (ArithmeticTypedSingleSetup.target H0) P)
 (And (ArithmeticTypedSourceTransfer.includes src (ArithmeticTypedSingleSetup.source H0)) (And (ArithmeticTypedSourceTransfer.includes (ArithmeticTypedSingleSetup.source H0) P)
 (And (conditions Q) (Le W0 (syntax_bound P)))))).
(** A provider chooses actual finite worker layouts and satisfies the bounded
    row/inequality formula. Its continuation can eliminate the resulting
    bounded existential tables in the EA context. *)
Definition provision G (e:fs) src dst (p:fs):=forall Goal,
 (forall J0 rho H0 P lim,ArithmeticSourceModelWitnesses.extends G J0 rho->
   derives J0 (model_frame (rename_parameters rho src) H0 P (rename_parameters rho dst) (rename_term rho (e 0)))->
   (forall k,derives J0 (ArithmeticTypedSourceApplicationDispatch.support H0 P (rename_parameters rho dst) (ArithmeticTypedSourceApplicationCases.act rho p) (ArithmeticTypedSourceFunctionHeads.mode k) lim))->
   derives J0 (rename_formula rho Goal))->derives G Goal.
Definition finish G (e:fs) src dst (p:fs) s
 (M:ArithmeticSourceTreeInduction.certificate G e) (SUB:derives G (fact (e 1) (Succ (e 0)) Substitute [Zero;p 4;p 7;s]))
 (LF:derives G (ArithmeticSourceEqualityPackets.equality src (p 0) (p 1) (p 2) (p 3) (pi (p 6) (p 7))))
 (LU:derives G (ArithmeticSourceEqualityPackets.equality src (p 0) (p 1) (p 4) (p 5) (p 6)))
 (AVAILABLE:provision G e src dst p):derives G (ArithmeticTypedSourceApplicationDispatch.out dst p s).
Proof.
 apply AVAILABLE;intros J0 rho H0 P lim move F0 SUP.
 pose proof (move _ M) as MM;rewrite model_rename in MM.
 pose proof (move _ SUB) as SU;rewrite fact_rename in SU.
 pose proof (move _ LF) as PF;rewrite ArithmeticSourceEqualityPackets.equality_rename in PF;unfold pi in PF;rewrite binary_rename in PF.
 pose proof (move _ LU) as PU;rewrite ArithmeticSourceEqualityPackets.equality_rename in PU.
 pose proof (and_left _ _ _ F0) as MH;apply and_right in F0;pose proof (and_left _ _ _ F0) as EXT;apply and_right in F0.
 pose proof (and_left _ _ _ F0) as COV;apply and_right in F0;pose proof (and_left _ _ _ F0) as IN;apply and_right in F0.
 rewrite ArithmeticTypedSourceApplicationDispatch.out_rename;eapply (ArithmeticTypedSourceApplicationDispatch.congruence J0 H0 P _ _ (rename_term rho (e 0)) (rename_term rho (e 1)) _ lim).
 - apply and_intro;[exact MH|apply and_intro;[exact EXT|apply and_intro;[exact IN|apply and_intro;[eapply and_left;exact F0|
    apply and_intro;[exact MM|apply and_intro;[eapply and_right;exact F0|exact SU]]]]]].
 - eapply equality_up;[exact COV|exact PF].
 - eapply equality_up;[exact COV|exact PU].
 - eapply ArithmeticTypedSourceFunctionHeads.complete;[exact (ArithmeticTypedLiftSetup.source_model J0 (ArithmeticTypedSingleSetup.lift_setup H0) (ArithmeticTypedSingleSetup.models J0 H0 MH))|exact SUP].
Defined.
Definition rule_code (b:bool) z C f f2 u u2 A B:=if b then pair_term (nc 14) (codes [z;C;A;B;f;f2;u;u2])
 else pair_term (nc 6) (codes [z;C;A;B;f;u]).
Lemma rule_code_rename b z C f f2 u u2 A B rho:rename_term rho (rule_code b z C f f2 u u2 A B)=
 rule_code b (rename_term rho z) (rename_term rho C) (rename_term rho f) (rename_term rho f2)
 (rename_term rho u) (rename_term rho u2) (rename_term rho A) (rename_term rho B).
Proof. destruct b;unfold rule_code;rewrite pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.
Definition work:=forall G b (e:fs) first mid last i d c r z C (p:fs) s,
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
 provision G e (ArithmeticSourceLocations.at_model mid) (ArithmeticSourceLocations.at_model last) p.
Definition at_middle G b (e:fs) first mid last i d c r n D z C f f2 u u2 A B s
 (R:work) (M:ArithmeticSourceTreeInduction.certificate G e) (RM:derives G (ArithmeticSourceStageConstruction.room e)) (SG:derives G (ArithmeticSourceLocations.supplied e))
 (FI:derives G (ArithmeticSourceLocations.begins e first)) (MI:derives G (ArithmeticSourceStageConstruction.funded e mid)) (LA:derives G (ArithmeticSourceLocations.ends e last))
 (EI:derives G (Eq (ArithmeticSourceLocations.index first) i)) (EM:derives G (Eq (ArithmeticSourceLocations.index mid) (child_end i d)))
 (LC:derives G (Le (Add i c) (ArithmeticSourceLocations.index last))) (REST:derives G (Le (Add (ArithmeticSourceLocations.index mid) (ArithmeticTypedSourceApplicationReserve.reserve r d)) (ArithmeticSourceLocations.index last)))
 (SUB:derives G (fact (e 1) (Succ (e 0)) Substitute [Zero;u;B;s]))
 (R0:derives G (Eq (rule_code b z C f f2 u u2 A B) r))
 (PARENT:derives G (source e c (ArithmeticSourcePacketAccess.claim b z C (binary TApp f u) (binary TApp f2 u2) s)))
 (HF:derives G (child ArithmeticSourcePacketWindow.template e d (ArithmeticSourcePacketAccess.claim b z C f f2 (pi A B))))
 (HU:derives G (child ArithmeticSourcePacketWindow.template e d (ArithmeticSourcePacketAccess.claim b z C u u2 A)))
 (PX:derives G (And (fact (e 1) (Succ (e 0)) Natural [z;n]) (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (ArithmeticSourceLocations.at_model first) n C D)))
 (BN:derives G (Le n (e 2))) (BD:derives G (Le D (e 2))):derives G
 (ArithmeticSourcePacketAccess.value b (ArithmeticSourceLocations.at_model last) n D (binary TApp f u) (binary TApp f2 u2) s).
Proof.
 assert (DIST:derives G (Le (Add (ArithmeticSourceLocations.index first) d) (ArithmeticSourceLocations.index mid))).
 { eapply right_equality;[apply symmetry;exact EM|eapply left_equality;[apply addition_left,symmetry;exact EI|apply reflexive]]. }
 pose proof (ArithmeticSourceLocations.infer G b e first mid z C f f2 (pi A B) d n D HF SG FI (and_left _ _ _ MI) DIST PX BN BD) as IF.
 pose proof (ArithmeticSourceLocations.infer G b e first mid z C u u2 A d n D HU SG FI (and_left _ _ _ MI) DIST PX BN BD) as IU.
 pose (p:=fields n D f (ArithmeticSourceCommonImages.rhs b f f2) u (ArithmeticSourceCommonImages.rhs b u u2) A B).
 pose proof (ArithmeticSourceCommonImages.as_equality _ b _ _ _ _ _ _ IF) as EF.
 pose proof (ArithmeticSourceCommonImages.as_equality _ b _ _ _ _ _ _ IU) as EU.
 assert (V:provision G e (ArithmeticSourceLocations.at_model mid) (ArithmeticSourceLocations.at_model last) p).
 { eapply (R G b e first mid last i d c r z C p s);[exact M|exact RM|exact SG|exact FI|exact MI|exact LA|exact EI|exact EM|exact LC|exact REST|exact SUB|
   destruct b;exact R0|destruct b;exact PARENT|exact PX|destruct b;exact HF|destruct b;exact HU|exact EF|exact EU]. }
 pose proof (finish G e (ArithmeticSourceLocations.at_model mid) (ArithmeticSourceLocations.at_model last) p s M SUB EF EU V) as X.
 destruct b;[exact X|eapply ArithmeticSourceCommonImages.left_packet;exact X].
Defined.
End ArithmeticTypedSourceApplicationWindow.
Print Assumptions ArithmeticTypedSourceApplicationWindow.at_middle.
