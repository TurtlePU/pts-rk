(** An explicit equality judgment retains a single readback value for both endpoints, their typings, and one normalized classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticRigidReadback ArithmeticTypedSourcePackets.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSortGrade ArithmeticTypedSourceImages ArithmeticSourceEqualityPackets ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticTypingInversion ArithmeticTreeDeductions.
Module ArithmeticSourceConversion.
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
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets.
Import ArithmeticTypedSourceImages.ArithmeticTypedSourceImages ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Definition sorted_classifier G P n D A B g w v (M:derives G (conditions P))
 (N:derives G (nat_value P g v)) (Y:derives G (equality_point P n D A B (sort g) w)) :
 derives G (ArithmeticTypedSourceImages.pair P n D A B (w 7) (w 5) (w 4) (w 8) (w 9) g v).
Proof.
 pose proof (classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ Y)) as C.
 pose proof (ArithmeticRigidReadback.leaf G false _ _ _ _ _ n g (w 3) (w 6) (normal_model _ _ M) (reading _ _ _ _ _ _ _ _ _ C)) as E.
 apply and_intro;[exact N|apply and_intro];eapply reclassify;[apply symmetry;exact E|eapply subject;eapply and_left;exact Y|apply symmetry;exact E|eapply and_right;exact Y].
Defined.
Definition change_type G P n D t A B g u T d i a j h v w (M:derives G (conditions P))
 (X:derives G (point P n D t A u T d i a j h v)) (Y:derives G (equality_point P n D A B (sort g) w)) :
 derives G (packet P n D t B).
Proof.
 pose proof (ArithmeticReadbackSortGrade.from_read _ _ _ _ _ _ M (reading _ _ _ _ _ _ _ _ _ (classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ Y)))) as K.
 pose proof (renaming _ _ S M) as MM;rewrite conditions_rename in MM.
 pose proof (renaming _ _ S X) as XX;rewrite point_rename in XX.
 pose proof (renaming _ _ S Y) as YY;rewrite equality_point_rename in YY.
 eapply ex_elim;[exact K|];unfold shift_formula;rewrite packet_rename.
 eapply ArithmeticTypedSourceImages.pack;eapply ArithmeticTypedSourceImages.convert;
 [apply under;exact MM|apply under;exact XX|eapply sorted_classifier;[apply under;exact MM|eapply and_right;apply here|apply under;exact YY]].
Defined.
Theorem conversion G P n D t A B g (M:derives G (conditions P))
 (X:derives G (packet P n D t A)) (Y:derives G (equality P n D A B (sort g))) : derives G (packet P n D t B).
Proof.
 pose proof (push 8 (bound P) G _ M) as K;unfold raise in K;rewrite conditions_rename in K.
 pose proof (push 8 (bound P) G _ Y) as F;unfold raise,sort in F;rewrite equality_rename,ArithmeticArgumentPruning.unary_rename in F.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact X];unfold raise;rewrite packet_rename.
 match goal with |-derives (?B::?J) _=>pose proof (push 10 (bound (up_parameters 8 P)) (B::J) _ (here J B)) as E;
 pose proof (push 10 (bound (up_parameters 8 P)) (B::J) _ (under _ _ _ K)) as L end.
 unfold raise in E,L;rewrite point_rename in E;rewrite conditions_rename in L.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply under;exact F];unfold raise;rewrite packet_rename.
 eapply (change_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Var);[apply under;exact L|apply under;exact E|apply here].
Qed.
Definition retarget_witness (x y:nat->term) g v i:=match i with
 |0=>v|1=>g|2=>y 9|3=>y 8|6=>y 7|_=>x i end.
Definition at_grade G P n D t u A B g v x y (M:derives G (conditions P))
 (X:derives G (equality_point P n D t u A x)) (Y:derives G (equality_point P n D A B (sort g) y))
 (N:derives G (nat_value P g v)) : derives G (equality P n D t u B).
Proof.
 pose proof (sorted_classifier _ _ _ _ _ _ _ _ _ M N Y) as C.
 eapply (pack _ _ _ _ _ _ _ (retarget_witness x y g v));apply and_intro.
 - eapply ArithmeticTypedSourceImages.convert;[exact M|eapply and_left;exact X|exact C].
 - eapply reclassify;[eapply unique;[exact M|eapply reading;eapply classifier;eapply and_left;exact X|eapply reading;eapply and_left;eapply and_right;exact C]|eapply and_right;exact X].
Defined.
Definition equality_points G P n D t u A B g x y (M:derives G (conditions P))
 (X:derives G (equality_point P n D t u A x)) (Y:derives G (equality_point P n D A B (sort g) y)):
 derives G (equality P n D t u B).
Proof.
 pose proof (ArithmeticReadbackSortGrade.from_read _ _ _ _ _ _ M (reading _ _ _ _ _ _ _ _ _ (classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ Y)))) as K.
 pose proof (renaming _ _ S M) as MM;rewrite conditions_rename in MM.
 pose proof (renaming _ _ S X) as XX;rewrite equality_point_rename in XX.
 pose proof (renaming _ _ S Y) as YY;rewrite equality_point_rename in YY.
 eapply ex_elim;[exact K|];unfold shift_formula;rewrite equality_rename.
 eapply at_grade;[apply under;exact MM|apply under;exact XX|apply under;exact YY|eapply and_right;apply here].
Defined.
Theorem equality_conversion G P n D t u A B g (M:derives G (conditions P))
 (X:derives G (equality P n D t u A)) (Y:derives G (equality P n D A B (sort g))) :
 derives G (equality P n D t u B).
Proof.
 pose proof (push 10 (bound P) G _ M) as K;unfold raise in K;rewrite conditions_rename in K.
 pose proof (push 10 (bound P) G _ Y) as F;unfold raise,sort in F;rewrite equality_rename,ArithmeticArgumentPruning.unary_rename in F.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact X];unfold raise;rewrite equality_rename.
 match goal with |-derives (?B::?J) _=>pose proof (push 10 (bound (up_parameters 10 P)) (B::J) _ (here J B)) as E;
 pose proof (push 10 (bound (up_parameters 10 P)) (B::J) _ (under _ _ _ K)) as L end.
 unfold raise in E,L;rewrite equality_point_rename in E;rewrite conditions_rename in L.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply under;exact F];unfold raise;rewrite equality_rename.
 eapply (equality_points _ _ _ _ _ _ _ _ _ _ Var);[apply under;exact L|apply under;exact E|apply here].
Qed.
End ArithmeticSourceConversion.
Print Assumptions ArithmeticSourceConversion.conversion.
Print Assumptions ArithmeticSourceConversion.equality_conversion.
