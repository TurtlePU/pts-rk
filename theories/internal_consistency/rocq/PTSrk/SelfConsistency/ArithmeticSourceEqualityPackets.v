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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.
Module ArithmeticSourceEqualityPackets.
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
Definition left_point P n D t A (w:nat->term):=
 point P n D t A (w 7) (w 6) (w 5) (w 4) (w 3) (w 2) (w 1) (w 0).
Definition equality_point P n D t u A w:=And (left_point P n D t A w) (image P n D u (w 6) (w 7) (w 8) (w 9)).
Definition equality P n D t u A:=ArithmeticBoundedQuantifierBlocks.exists_block 10 (bound P)
 (equality_point (up_parameters 10 P) (up 10 n) (up 10 D) (up 10 t) (up 10 u) (up 10 A) Var).
Lemma equality_point_rename P n D t u A w f : rename_formula f (equality_point P n D t u A w)=equality_point
 (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f u) (rename_term f A) (fun z=>rename_term f (w z)).
Proof. unfold equality_point,left_point;cbn [rename_formula];rewrite point_rename,image_rename;reflexivity. Qed.
Lemma equality_point_subst P n D t u A w s : subst_formula s (equality_point P n D t u A w)=equality_point
 (subst_parameters s P) (subst_term s n) (subst_term s D) (subst_term s t) (subst_term s u) (subst_term s A) (fun z=>subst_term s (w z)).
Proof. unfold equality_point,left_point;cbn [subst_formula];rewrite point_subst,image_subst;reflexivity. Qed.
Lemma equality_rename P n D t u A f : rename_formula f (equality P n D t u A)=equality
 (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f u) (rename_term f A).
Proof. unfold equality;rewrite block_rename,equality_point_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma equality_subst P n D t u A s : subst_formula s (equality P n D t u A)=equality
 (subst_parameters s P) (subst_term s n) (subst_term s D) (subst_term s t) (subst_term s u) (subst_term s A).
Proof. unfold equality;rewrite ArithmeticGroundHornSyntax.block_subst,equality_point_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma equality_bounded P n D t u A : bounded (equality P n D t u A).
Proof. apply exists_bounded;unfold equality_point,left_point,point,image,nat_value,read,typing,normal;repeat first [apply fact_bounded|apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_and]. Qed.
Definition right_point G P n D t u A w (E:derives G (equality_point P n D t u A w)) :
 derives G (point P n D u A (w 7) (w 6) (w 8) (w 9) (w 3) (w 2) (w 1) (w 0)).
Proof. apply and_intro;[do 2 eapply and_left;exact E|apply and_intro;[eapply and_right;exact E|eapply classifier;eapply and_left;exact E]]. Defined.
Definition pack G P n D t u A w (E:derives G (equality_point P n D t u A w)) : derives G (equality P n D t u A).
Proof.
 pose proof (and_left _ _ _ E) as X;pose proof (and_right _ _ _ E) as Y.
 pose proof (subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ X) as T;pose proof (classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ X) as C.
 pose proof (reading _ _ _ _ _ _ _ _ _ T) as RT;pose proof (self _ _ _ _ _ _ _ _ _ T) as IT.
 pose proof (reading _ _ _ _ _ _ _ _ _ C) as RC;pose proof (self _ _ _ _ _ _ _ _ _ C) as IC.
 pose proof (reading _ _ _ _ _ _ _ _ _ Y) as RY;pose proof (self _ _ _ _ _ _ _ _ _ Y) as IY.
 pose proof (and_left _ _ _ X) as N.
 eapply (ArithmeticWitnessAssignments.witnesses _ 10 _ _ w).
 - intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]] Hi;try lia.
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 1 N)|apply extend_left].
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 N)|apply extend_left].
   + exact (read_bound _ _ _ _ _ _ 2 IC).
   + exact (read_bound _ _ _ _ _ _ 2 RC).
   + exact (read_bound _ _ _ _ _ _ 2 IT).
   + exact (read_bound _ _ _ _ _ _ 2 RT).
   + exact (read_bound _ _ _ _ _ _ 3 RC).
   + exact (read_bound _ _ _ _ _ _ 3 RT).
   + exact (read_bound _ _ _ _ _ _ 2 RY).
   + exact (read_bound _ _ _ _ _ _ 2 IY).
 - rewrite equality_point_subst,parameters_assign,!assign_up;exact E.
Defined.
Definition duplicate (w:nat->term) z:=match z with 8=>w 5|9=>w 4|_=>w z end.
Definition reflexive G P n D t A (X:derives G (packet P n D t A)) : derives G (equality P n D t t A).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact X];unfold raise;rewrite equality_rename.
 eapply (pack _ _ _ _ _ _ _ (duplicate Var));apply and_intro;[apply here|eapply subject;apply here].
Defined.
Definition reverse (w:nat->term) z:=match z with 5=>w 8|4=>w 9|8=>w 5|9=>w 4|_=>w z end.
Definition symmetric G P n D t u A (X:derives G (equality P n D t u A)) : derives G (equality P n D u t A).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact X];unfold raise;rewrite equality_rename.
 eapply (pack _ _ _ _ _ _ _ (reverse Var));apply and_intro;[eapply (right_point _ _ _ _ _ _ _ Var);apply here|eapply subject;eapply and_left;apply here].
Defined.
Definition change_result G P n D t A u v d i (E:derives G (Eq u v)) (H:derives G (image P n D t A u d i)) :
 derives G (image P n D t A v d i).
Proof.
 pose proof (eq_subst G u v (image (rename_parameters S P) (shift_term n) (shift_term D) (shift_term t)
 (shift_term A) (Var 0) (shift_term d) (shift_term i))) as K.
 unfold inst in K;rewrite !image_subst,!parameters_inst,!instantiate_shift_term in K;exact (K E H).
Defined.
Definition concatenate G P n D t u v A (x y:nat->term) (M:derives G (conditions P))
 (X:derives G (equality_point P n D t u A x)) (Y:derives G (equality_point P n D u v A y)) :
 derives G (equality P n D t v A).
Proof.
 pose (w:=fun i=>match i with 8=>y 8|9=>y 9|_=>x i end).
 eapply (pack _ _ _ _ _ _ _ w);apply and_intro;[eapply and_left;exact X|].
 eapply change_result;[eapply unique;[exact M|eapply reading;eapply subject;eapply and_left;exact Y|eapply reading;eapply and_right;exact X]|].
 eapply reclassify;[eapply unique;[exact M|eapply reading;eapply classifier;eapply and_left;exact Y|eapply reading;eapply classifier;eapply and_left;exact X]|eapply and_right;exact Y].
Defined.
Definition transitive G P n D t u v A (M:derives G (conditions P))
 (X:derives G (equality P n D t u A)) (Y:derives G (equality P n D u v A)) : derives G (equality P n D t v A).
Proof.
 pose proof (push 10 (bound P) G _ M) as K;unfold raise in K;rewrite conditions_rename in K.
 pose proof (push 10 (bound P) G _ Y) as F;unfold raise in F;rewrite equality_rename in F.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact X];unfold raise;rewrite equality_rename.
 match goal with |-derives (?B::?J) _=>pose proof (push 10 (bound (up_parameters 10 P)) (B::J) _ (here J B)) as E;
 pose proof (push 10 (bound (up_parameters 10 P)) (B::J) _ (under _ _ _ K)) as L end.
 unfold raise in E,L;rewrite equality_point_rename in E;rewrite conditions_rename in L.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply under;exact F];unfold raise;rewrite equality_rename.
 eapply (concatenate _ _ _ _ _ _ _ _ _ Var);[apply under;exact L|apply under;exact E|apply here].
Defined.
End ArithmeticSourceEqualityPackets.
Print Assumptions ArithmeticSourceEqualityPackets.reflexive.
Print Assumptions ArithmeticSourceEqualityPackets.symmetric.
Print Assumptions ArithmeticSourceEqualityPackets.transitive.
