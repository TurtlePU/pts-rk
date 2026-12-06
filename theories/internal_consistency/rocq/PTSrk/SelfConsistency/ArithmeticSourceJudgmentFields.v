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
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketAccess.
Module ArithmeticSourceJudgmentFields.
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
Import ArithmeticSourcePacketAccess.ArithmeticSourcePacketAccess.
Definition child_bound G b e c z C t u A (P:derives G (child W.template e c (claim b z C t u A))):
 derives G (Le (claim b z C t u A) (e 0)).
Proof.
 eapply ex_elim;[exact P|];unfold shift_formula;cbn [rename_formula].
 apply reflects;exact (field_bound _ _ _ _ _ 1 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (here _ _))))).
Defined.
Definition extra (b:bool) (t u:term):=if b then u else t.
Local Ltac component:=first [apply ArithmeticOrderDeductions.reflexive|
 lazymatch goal with |-derives ?G (Le ?s (pair_term ?x ?y))=>
 first [apply (transitive G s x _);[component|apply forget_successor,ArithmeticPairDeductions.left_bound]|
 apply (transitive G s y _);[component|apply forget_successor,ArithmeticPairDeductions.right_bound]] end].
Definition chosen G b e a z C t u A (L:bound_fields G e a) (Sg:derives G (W.stage e a))
 (B:derives G (Le (claim b z C t u A) (e 0))):
 bound_fields G e (select a z C t (extra b t u) A).
Proof.
 assert (X:derives G (Le (claim b z C t u A) (e 2))).
 { eapply transitive;[exact B|];eapply transitive;[|exact (L 2 ltac:(lia))].
   eapply and_left;do 4 eapply and_right;exact Sg. }
 apply select_bounded;[exact L|..].
 all: eapply transitive;[|exact X].
 all: destruct b;unfold claim,ej,tj,unary,extra;component.
Defined.
Theorem request G b e a c z C t u A (P:derives G (child W.template e c (claim b z C t u A)))
 (L:bound_fields G e a) (SL:derives G (Le (Add (a 0) c) (a 1)))
 (Sg:derives G (W.stage e a)) (X:derives G (prefix e a z C)):
 derives G (value b (W.output a) (a 14) (a 15) t u A).
Proof.
 pose proof (chosen G b e a z C t u A L Sg (child_bound _ _ _ _ _ _ _ _ _ P)) as K.
 destruct b;[exact (from_child G true e a c z C t u A P K SL Sg X)|exact (from_child G false e a c z C t t A P K SL Sg X)].
Defined.
Definition prefix_equal G e a z C k D (Z:derives G (Eq z k)) (K:derives G (Eq C D))
 (P:derives G (prefix e a z C)):derives G (prefix e a k D).
Proof.
 apply and_intro.
 - eapply ArithmeticCheckerFacts.two_equal;[exact Z|apply eq_reflexivity|eapply and_left;exact P].
 - pose proof (eq_subst G C D (Prefix.prefix (shift_term (e 0)) (shift_term (e 1)) (rename_parameters S (W.input a)) (shift_term (a 14)) (Var 0) (shift_term (a 15)))) as H.
   unfold inst in H;rewrite !Prefix.prefix_subst,!parameters_inst,!instantiate_shift_term in H;apply H;[exact K|eapply and_right;exact P].
Defined.
Definition value_equal G b P n D t u A x y B (T:derives G (Eq t x)) (U:derives G (Eq u y)) (K:derives G (Eq A B))
 (Y:derives G (value b P n D t u A)):derives G (value b P n D x y B).
Proof.
 pose proof (eq_subst G t x (value b (rename_parameters S P) (shift_term n) (shift_term D) (Var 0) (shift_term u) (shift_term A))) as F.
 pose proof (eq_subst G u y (value b (rename_parameters S P) (shift_term n) (shift_term D) (shift_term x) (Var 0) (shift_term A))) as H.
 pose proof (eq_subst G A B (value b (rename_parameters S P) (shift_term n) (shift_term D) (shift_term x) (shift_term y) (Var 0))) as J.
 unfold inst in F,H,J;rewrite !value_subst,!parameters_inst,!instantiate_shift_term in F,H,J.
 exact (J K (H U (F T Y))).
Defined.
Definition ej_fields G z C t u A k D x y B (E:derives G (Eq (ej z C t u A) (ej k D x y B))) :
 (derives G (Eq z k) * (derives G (Eq C D) * (derives G (Eq t x) * (derives G (Eq u y) * derives G (Eq A B)))))%type.
Proof.
 pose proof (ArithmeticTreeDeductions.unary_injective _ _ _ _ E) as I.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ I) as J;pose proof (ArithmeticPairDeductions.second _ _ _ _ _ J) as K.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ K) as L.
 repeat split;first [exact (ArithmeticPairDeductions.first _ _ _ _ _ I)|exact (ArithmeticPairDeductions.first _ _ _ _ _ J)|
 exact (ArithmeticPairDeductions.first _ _ _ _ _ K)|exact (ArithmeticPairDeductions.first _ _ _ _ _ L)|exact (ArithmeticPairDeductions.second _ _ _ _ _ L)].
Defined.
End ArithmeticSourceJudgmentFields.
Print Assumptions ArithmeticSourceJudgmentFields.request.
