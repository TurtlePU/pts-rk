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
Module ArithmeticSourcePacketAccess.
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
Module Prefix:=ArithmeticTypedSourceImagePrefix.ArithmeticTypedSourceImagePrefix.
Module Images:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module Equal:=ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Module Models:=ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.

Module W:=ArithmeticSourcePacketWindow.ArithmeticSourcePacketWindow.
Definition claim (b:bool) z C t u A:=if b then ej z C t u A else tj z C t A.
Definition value (b:bool) P n D t u A:=if b then Equal.equality P n D t u A else Images.packet P n D t A.
Lemma claim_rename b z C t u A f : rename_term f (claim b z C t u A)=
 claim b (rename_term f z) (rename_term f C) (rename_term f t) (rename_term f u) (rename_term f A).
Proof. destruct b;[apply ArithmeticTypedSourceApplicationRules.ej_rename|apply ArithmeticTypedSourceTreeViews.tj_rename]. Qed.
Lemma value_rename b P n D t u A f : rename_formula f (value b P n D t u A)=
 value b (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f u) (rename_term f A).
Proof. destruct b;[apply Equal.equality_rename|apply Images.packet_rename]. Qed.
Lemma value_subst b P n D t u A s : subst_formula s (value b P n D t u A)=
 value b (subst_parameters s P) (subst_term s n) (subst_term s D) (subst_term s t) (subst_term s u) (subst_term s A).
Proof. destruct b;[apply Equal.equality_subst|apply Images.packet_subst]. Qed.
Definition select (a:nat->term) z C t u A i:=match i with 16=>z|17=>C|18=>t|19=>u|20=>A|_=>a i end.
Definition prefix (e a:nat->term) z C:=And (fact (e 1) (Succ (e 0)) Natural [z;a 14])
 (Prefix.prefix (e 0) (e 1) (W.input a) (a 14) C (a 15)).
Lemma prefix_rename e a z C f : rename_formula f (prefix e a z C)=prefix (acted f e) (acted f a) (rename_term f z) (rename_term f C).
Proof. unfold prefix;cbn [rename_formula];rewrite fact_rename,Prefix.prefix_rename,W.input_rename;reflexivity. Qed.
Definition bound_fields G (e a:nat->term):=forall i,i<21->derives G (Le (a i) (e 2)).
Definition select_bounded G e a z C t u A (L:bound_fields G e a)
 (Z:derives G (Le z (e 2))) (K:derives G (Le C (e 2))) (T:derives G (Le t (e 2)))
 (U:derives G (Le u (e 2))) (B:derives G (Le A (e 2))):bound_fields G e (select a z C t u A).
Proof. intros i I;do 21 (destruct i as [|i];[first [assumption|apply L;lia]|]);lia. Defined.
Definition extract G b e a c z C t u A (P:derives G (W.covered e c (claim b z C t u A)))
 (L:bound_fields G e (select a z C t u A)) (SL:derives G (Le (Add (a 0) c) (a 1)))
 (Sg:derives G (W.stage e a)) (X:derives G (prefix e a z C)):derives G (value b (W.output a) (a 14) (a 15) t u A).
Proof.
 pose proof (W.observe _ _ _ _ _ L P) as Y.
 pose proof (imp_elim _ _ _ Y SL) as K.
 assert (D:derives G (W.base e (select a z C t u A))) by (apply and_intro;[exact Sg|exact X]).
 pose proof (imp_elim _ _ _ K D) as J;destruct b;[eapply imp_elim;[eapply and_right;exact J|apply eq_reflexivity]|eapply imp_elim;[eapply and_left;exact J|apply eq_reflexivity]].
Defined.
Definition from_child G b e a c z C t u A (P:derives G (child W.template e c (claim b z C t u A)))
 (L:bound_fields G e (select a z C t u A)) (SL:derives G (Le (Add (a 0) c) (a 1)))
 (Sg:derives G (W.stage e a)) (X:derives G (prefix e a z C)):derives G (value b (W.output a) (a 14) (a 15) t u A).
Proof.
 pose proof (renaming _ _ S SL) as D;pose proof (renaming _ _ S Sg) as H;rewrite W.stage_rename in H.
 pose proof (renaming _ _ S X) as PX;rewrite prefix_rename in PX.
 eapply ex_elim;[exact P|];unfold shift_formula;rewrite value_rename,W.output_rename.
 eapply (extract _ b (acted S e) (acted S a) (Var 0)).
 - rewrite <-claim_rename,<-W.template_exact;eapply and_right;eapply and_right;eapply and_right;apply here.
 - intros i I;apply under;pose proof (renaming _ _ S (L i I)) as B.
   do 21 (destruct i as [|i];[exact B|]);lia.
 - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;eapply ArithmeticCallBounds.forget_successor;eapply and_left;eapply and_right;apply here|apply under;exact D].
 - apply under;exact H.
 - apply under;exact PX.
Defined.
End ArithmeticSourcePacketAccess.
Print Assumptions ArithmeticSourcePacketAccess.from_child.
