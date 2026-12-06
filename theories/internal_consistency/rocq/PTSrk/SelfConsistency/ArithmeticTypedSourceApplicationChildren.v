(** Joint exposure of original source application premises. Equality and
    typing use the same normalized operands, with explicit reads of both
    original right endpoints when the source rule is congruence. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticReadbackLambdaCases ArithmeticNormalizedInversion ArithmeticRelativeHornActions ArithmeticNormalizedFacts.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductRead ArithmeticTypingInversion ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticNaturalFunctionality ArithmeticMaximumFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductTyping.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticTypedSourceImageApplication.
Module ArithmeticTypedSourceApplicationChildren.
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
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
Module X:=ArithmeticTypedSourceImageApplication.ArithmeticTypedSourceImageApplication.
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module E:=ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Definition points P n D f f2 u u2 A B (w:nat->term):=And
 (X.inputs P n D f u A B (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6))
 (And (read P n f2 (w 7) (w 0)) (read P n u2 (w 8) (w 1))).
Definition prepared P n D f f2 u u2 A B:=ArithmeticBoundedQuantifierBlocks.exists_block 9 (bound P)
 (points (up_parameters 9 P) (up 9 n) (up 9 D) (up 9 f) (up 9 f2)
 (up 9 u) (up 9 u2) (up 9 A) (up 9 B) Var).
Lemma points_rename P n D f f2 u u2 A B w rho:rename_formula rho (points P n D f f2 u u2 A B w)=
 points (rename_parameters rho P) (rename_term rho n) (rename_term rho D) (rename_term rho f)
 (rename_term rho f2) (rename_term rho u) (rename_term rho u2) (rename_term rho A) (rename_term rho B) (fun i=>rename_term rho (w i)).
Proof. unfold points;cbn [rename_formula];rewrite X.inputs_rename,!read_rename;reflexivity. Qed.
Lemma inputs_subst P n D f u A B F x df fi du ui z rho:subst_formula rho (X.inputs P n D f u A B F x df fi du ui z)=
 X.inputs (subst_parameters rho P) (subst_term rho n) (subst_term rho D) (subst_term rho f) (subst_term rho u)
 (subst_term rho A) (subst_term rho B) (subst_term rho F) (subst_term rho x) (subst_term rho df) (subst_term rho fi)
 (subst_term rho du) (subst_term rho ui) (subst_term rho z).
Proof. unfold X.inputs,bound;rewrite ArithmeticGroundHornSyntax.block_subst,X.values_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma points_subst P n D f f2 u u2 A B w rho:subst_formula rho (points P n D f f2 u u2 A B w)=
 points (subst_parameters rho P) (subst_term rho n) (subst_term rho D) (subst_term rho f)
 (subst_term rho f2) (subst_term rho u) (subst_term rho u2) (subst_term rho A) (subst_term rho B) (fun i=>subst_term rho (w i)).
Proof. unfold points;cbn [subst_formula];rewrite inputs_subst,!read_subst;reflexivity. Qed.
Lemma prepared_rename P n D f f2 u u2 A B rho:rename_formula rho (prepared P n D f f2 u u2 A B)=
 prepared (rename_parameters rho P) (rename_term rho n) (rename_term rho D) (rename_term rho f)
 (rename_term rho f2) (rename_term rho u) (rename_term rho u2) (rename_term rho A) (rename_term rho B).
Proof. unfold prepared;rewrite block_rename,points_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Definition from_points G P n D f f2 u u2 A B l r (HM:derives G (conditions P))
 (HF:derives G (E.equality_point P n D f f2 (pi A B) l)) (HU:derives G (E.equality_point P n D u u2 A r)):
 derives G (prepared P n D f f2 u u2 A B).
Proof.
 pose proof (and_left _ _ _ HF) as LF;pose proof (and_left _ _ _ HU) as LU.
 pose proof (I.subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ LF) as IF;pose proof (I.subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ LU) as IU.
 pose proof (I.reading _ _ _ _ _ _ _ _ _ IF) as RF;pose proof (I.self _ _ _ _ _ _ _ _ _ IF) as SF.
 pose proof (I.reading _ _ _ _ _ _ _ _ _ IU) as RU;pose proof (I.self _ _ _ _ _ _ _ _ _ IU) as SU.
 pose proof (and_left _ _ _ LF) as NG;pose proof (I.reading _ _ _ _ _ _ _ _ _ (and_right _ _ _ HF)) as RF2.
 pose proof (I.reading _ _ _ _ _ _ _ _ _ (and_right _ _ _ HU)) as RU2.
 eapply (ArithmeticWitnessAssignments.witnesses _ 9 _ _ (fun i=>match i with 0=>l 7|1=>r 7|2=>l 5|3=>l 4|4=>r 5|5=>r 4|6=>l 0|7=>l 8|_=>r 8 end)).
 - intros [|[|[|[|[|[|[|[|[|i]]]]]]]]] K;try lia.
   + exact (read_bound _ _ _ _ _ _ 3 RF).
   + exact (read_bound _ _ _ _ _ _ 3 RU).
   + exact (read_bound _ _ _ _ _ _ 2 RF).
   + exact (read_bound _ _ _ _ _ _ 2 SF).
   + exact (read_bound _ _ _ _ _ _ 2 RU).
   + exact (read_bound _ _ _ _ _ _ 2 SU).
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 1 NG)|apply extend_left].
   + exact (read_bound _ _ _ _ _ _ 2 RF2).
   + exact (read_bound _ _ _ _ _ _ 2 RU2).
 - rewrite points_subst,parameters_assign,!assign_up;apply and_intro;[eapply X.expose;[exact HM|exact LF|exact LU]|apply and_intro;assumption].
Defined.
Definition with_left G P n D f f2 u u2 A B l (HM:derives G (conditions P))
 (HF:derives G (E.equality_point P n D f f2 (pi A B) l)) (HU:derives G (E.equality P n D u u2 A)):
 derives G (prepared P n D f f2 u u2 A B).
Proof.
 pose proof (push 10 (bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 10 (bound P) G _ HF) as PF;unfold raise in PF;rewrite E.equality_point_rename in PF;unfold pi in PF;rewrite binary_rename in PF.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HU];unfold raise;rewrite prepared_rename.
 eapply from_points;[apply under;exact PM|apply under;exact PF|apply here].
Defined.
Theorem equality G P n D f f2 u u2 A B (HM:derives G (conditions P))
 (HF:derives G (E.equality P n D f f2 (pi A B))) (HU:derives G (E.equality P n D u u2 A)):
 derives G (prepared P n D f f2 u u2 A B).
Proof.
 pose proof (push 10 (bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 10 (bound P) G _ HU) as PU;unfold raise in PU;rewrite E.equality_rename in PU.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HF];unfold raise;rewrite prepared_rename.
 eapply with_left;[apply under;exact PM|unfold pi;rewrite <-binary_rename;apply here|apply under;exact PU].
Qed.
Theorem typing G P n D f u A B (HM:derives G (conditions P))
 (HF:derives G (I.packet P n D f (pi A B))) (HU:derives G (I.packet P n D u A)):
 derives G (prepared P n D f f u u A B).
Proof. eapply equality;[exact HM|eapply E.reflexive;exact HF|eapply E.reflexive;exact HU]. Qed.
End ArithmeticTypedSourceApplicationChildren.
Print Assumptions ArithmeticTypedSourceApplicationChildren.equality.
Print Assumptions ArithmeticTypedSourceApplicationChildren.typing.
