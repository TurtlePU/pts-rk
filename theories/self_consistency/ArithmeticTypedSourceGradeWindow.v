(** The original paid source interval with a second conclusion bounding the
    grade of the original classifier by the actual source proof code. *)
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
Module ArithmeticTypedSourceGradeWindow.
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
Definition want b j c (a:nat->term):=Imp (Eq (claim b (a 16) (a 17) (a 18) (a 19) (a 20)) j)
 (grade (output a) (a 14) (a 15) (a 20) c).
Definition inspect e c j a:=Imp (Le (Add (a 0) c) (a 1)) (Imp (ArithmeticSourcePacketWindow.base e a)
 (And (want false j c a) (want true j c a))).
Definition covered e c j:=ArithmeticBoundedQuantifierBlocks.alls 21 (e 2) (inspect (fun i=>up 21 (e i)) (up 21 c) (up 21 j) Var).
Lemma want_rename b j c a f:rename_formula f (want b j c a)=want b (rename_term f j) (rename_term f c) (acted f a).
Proof. unfold want;cbn [rename_formula];rewrite ArithmeticSourcePacketAccess.claim_rename,ArithmeticTypedSourceGradeCertificate.grade_rename,ArithmeticSourcePacketWindow.output_rename;reflexivity. Qed.
Lemma want_subst b j c a s:subst_formula s (want b j c a)=want b (subst_term s j) (subst_term s c) (replaced s a).
Proof. unfold want;cbn [subst_formula];destruct b;rewrite ArithmeticTypedSourceGradeCertificate.grade_subst,ArithmeticSourcePacketWindow.output_subst;reflexivity. Qed.
Lemma inspect_rename e c j a f:rename_formula f (inspect e c j a)=inspect (acted f e) (rename_term f c) (rename_term f j) (acted f a).
Proof. unfold inspect;cbn [rename_formula];rewrite ArithmeticSourcePacketWindow.base_rename,!want_rename;reflexivity. Qed.
Lemma inspect_subst e c j a s:subst_formula s (inspect e c j a)=inspect (replaced s e) (subst_term s c) (subst_term s j) (replaced s a).
Proof. unfold inspect;cbn [subst_formula];rewrite ArithmeticSourcePacketWindow.base_subst,!want_subst;reflexivity. Qed.
Lemma inspect_ext e a x y c j (E:forall z,e z=x z) (K:forall z,z<21->a z=y z):inspect e c j a=inspect x c j y.
Proof. unfold inspect,want,ArithmeticSourcePacketWindow.base,ArithmeticSourcePacketWindow.stage,ArithmeticSourcePacketWindow.input,ArithmeticSourcePacketWindow.output;repeat rewrite E;
 repeat match goal with |-context[a ?i]=>rewrite (K i) by lia end;reflexivity. Qed.
Lemma covered_rename e c j f:rename_formula f (covered e c j)=covered (acted f e) (rename_term f c) (rename_term f j).
Proof. unfold covered;rewrite all_block_rename,inspect_rename,!up_rename;f_equal;apply inspect_ext;[intro z;apply up_rename|intro z;intro K;unfold acted;cbn [rename_term];rewrite lift_many_before by lia;reflexivity]. Qed.
Lemma covered_subst e c j s:subst_formula s (covered e c j)=covered (replaced s e) (subst_term s c) (subst_term s j).
Proof. unfold covered;rewrite ArithmeticUniversalBlocks.block_subst,inspect_subst,!lifted_up;f_equal;apply inspect_ext;[intro z;apply lifted_up|intro z;intro K;unfold replaced;cbn [subst_term];apply lifts_before;exact K]. Qed.
Definition template:=let e:=fun z=>Var (S(S z)) in Imp (cap e (Var 1))
 (And ArithmeticSourcePacketWindow.template (covered e (Var 1) (Var 0))).
Lemma exact_template e c j:result template e c j=Imp (cap e c) (And (ArithmeticSourcePacketWindow.covered e c j) (covered e c j)).
Proof. unfold template,result;cbn [subst_formula];rewrite ArithmeticTermTowerBounds.iterate_subst,covered_subst;change (subst_formula (args e c j) ArithmeticSourcePacketWindow.template) with (result ArithmeticSourcePacketWindow.template e c j);rewrite ArithmeticSourcePacketWindow.template_exact;reflexivity. Qed.
Lemma bounded_template:bounded template.
Proof. apply bounded_imp;[constructor|apply bounded_and;[apply ArithmeticSourcePacketWindow.template_bounded|]].
 apply alls_bounded;unfold inspect,want,ArithmeticSourcePacketWindow.base,ArithmeticSourcePacketWindow.stage.
 repeat first [apply ArithmeticTypedSourceGradeCertificate.grade_bounded|apply ArithmeticTypedSourceImagePrefix.prefix_bounded|
 apply ArithmeticTypedLiftModelActions.normal_conditions_bounded|apply ArithmeticTowerSyntax.segment_bounded|
 apply ArithmeticBoundedDigits.digit_bounded|apply fact_bounded|apply bounded_imp|apply bounded_and|constructor].
Qed.
Definition observe G e c j a (L:ArithmeticSourcePacketAccess.bound_fields G e a) (H:derives G (covered e c j)):derives G (inspect e c j a).
Proof. pose proof (ArithmeticUniversalBlocks.assigned 21 G (e 2) _ a L H) as X;rewrite inspect_subst,!assign_up in X.
 erewrite inspect_ext in X;[exact X|intro i;apply assign_up|intros i K;apply assign_before;exact K]. Defined.
Definition smaller G (e:nat->term) d c (D:derives G (Le d c)) (C:derives G (cap e c)):derives G (cap e d).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact D|exact C]. Defined.
Definition recover G e c j (C:derives G (cap e c)) (H:derives G (result template e c j)):derives G (result ArithmeticSourcePacketWindow.template e c j).
Proof. rewrite exact_template in H;rewrite ArithmeticSourcePacketWindow.template_exact;eapply and_left;exact (imp_elim _ _ _ H C). Defined.
Definition old_before G e c (C:derives G (cap e c)) (H:derives G (before (property template e) c)):derives G (before (property ArithmeticSourcePacketWindow.template e) c).
Proof.
 pose proof (renaming _ _ S C) as PC;cbn [rename_formula] in PC;rewrite ArithmeticTermTowerBounds.iterate_rename in PC.
 pose proof (renaming _ _ S H) as PH;rewrite before_rename,property_rename in PH.
 apply all_intro,imp_intro,imp_intro.
 match goal with |-derives ?J _=>change (derives J (row ArithmeticSourcePacketWindow.template (acted S e) (Var 0))) end.
 match goal with |-derives (?X::?CX) _=>pose proof (here CX X) as LT end.
 match goal with |-derives ?J _=>assert (OLD:derives J (row template (acted S e) (Var 0))) end.
 { pose proof (use_row _ _ _ _ (under _ _ _ (under _ _ _ PH)) LT) as U;rewrite property_inst in U;exact U. }
 match goal with |-derives ?J _=>assert (CC:derives J (cap (acted S e) (Var 0))) by (eapply smaller;[apply forget_successor;exact LT|do 2 apply under;exact PC]) end.
 pose proof (renaming _ _ S CC) as CP;cbn [rename_formula] in CP;rewrite ArithmeticTermTowerBounds.iterate_rename in CP.
 pose proof (renaming _ _ S OLD) as OP;rewrite row_rename in OP.
 unfold row;apply all_intro,imp_intro,imp_intro.
 eapply (recover _ (acted S (acted S e)) (Var 1) (Var 0));[do 2 apply under;exact CP|eapply at_row;[do 2 apply under;exact OP|apply here]].
Defined.
Definition extract G b e a c z C t u A (P:derives G (covered e c (claim b z C t u A)))
 (L:ArithmeticSourcePacketAccess.bound_fields G e (ArithmeticSourcePacketAccess.select a z C t u A)) (SL:derives G (Le (Add (a 0) c) (a 1)))
 (SG:derives G (ArithmeticSourcePacketWindow.stage e a)) (X:derives G (ArithmeticSourcePacketAccess.prefix e a z C)):
 derives G (grade (output a) (a 14) (a 15) A c).
Proof. pose proof (observe _ _ _ _ _ L P) as I;pose proof (imp_elim _ _ _ I SL) as Y.
 assert (BO:derives G (ArithmeticSourcePacketWindow.base e (ArithmeticSourcePacketAccess.select a z C t u A))) by (apply and_intro;[exact SG|exact X]).
 pose proof (imp_elim _ _ _ Y BO) as K;destruct b;eapply imp_elim;[eapply and_right;exact K|apply eq_reflexivity|eapply and_left;exact K|apply eq_reflexivity].
Defined.
End ArithmeticTypedSourceGradeWindow.
Print Assumptions ArithmeticTypedSourceGradeWindow.old_before.
Print Assumptions ArithmeticTypedSourceGradeWindow.bounded_template.
