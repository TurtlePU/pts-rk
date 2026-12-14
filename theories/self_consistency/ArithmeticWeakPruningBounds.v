(** A fixed accepted dummy shape and an elementary source-code envelope
+    for weak certificates. No annotated term is changed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticHeadReadbackEnvelope ArithmeticNeutralReadbackEnvelope ArithmeticQuoteSlack ArithmeticNumeralExponent ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticExponentLaws ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticWeakReadbackConstructors.
Module ArithmeticWeakPruningBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.
Definition dummy:=unary CVar (atom TSort).
Definition beta:=binary SContract dummy dummy.
Definition exponent t:=ArithmeticHeadReadbackEnvelope.exponent Zero (Succ (Succ t)).
Definition data A:=Exp (exponent A).
Definition limit A:=Add (Add (query AShape [atom TSort]) (query NShape [dummy]))
 (query WeakTarget [A;A;data A;A]).
Lemma dummy_rename rho : rename_term rho dummy=dummy.
Proof. reflexivity. Qed.
Lemma dummy_subst sigma : subst_term sigma dummy=dummy.
Proof. reflexivity. Qed.
Lemma beta_rename rho : rename_term rho beta=beta.
Proof. reflexivity. Qed.
Lemma beta_subst sigma : subst_term sigma beta=beta.
Proof. reflexivity. Qed.
Lemma exponent_rename t rho : rename_term rho (exponent t)=exponent (rename_term rho t).
Proof. unfold exponent;rewrite ArithmeticHeadReadbackEnvelope.exponent_rename;reflexivity. Qed.
Lemma exponent_subst t sigma : subst_term sigma (exponent t)=exponent (subst_term sigma t).
Proof. unfold exponent;rewrite ArithmeticHeadReadbackEnvelope.exponent_subst;reflexivity. Qed.
Lemma data_rename A rho : rename_term rho (data A)=data (rename_term rho A).
Proof. unfold data;cbn [rename_term];rewrite exponent_rename;reflexivity. Qed.
Lemma data_subst A sigma : subst_term sigma (data A)=data (subst_term sigma A).
Proof. unfold data;cbn [subst_term];rewrite exponent_subst;reflexivity. Qed.
Lemma limit_rename A rho : rename_term rho (limit A)=limit (rename_term rho A).
Proof. unfold limit,query;cbn [rename_term];rewrite !invoke_rename;cbn [map rename_term];rewrite data_rename;reflexivity. Qed.
Lemma limit_subst A sigma : subst_term sigma (limit A)=limit (subst_term sigma A).
Proof. unfold limit,query;cbn [subst_term];rewrite !invoke_subst;cbn [map subst_term];rewrite data_subst;reflexivity. Qed.
Definition monotone G t u (HT:derives G (Le t u)) : derives G (Le (exponent t) (exponent u)).
Proof. apply ArithmeticHeadReadbackEnvelope.monotone;do 2 apply successor_monotone;exact HT. Defined.
Definition code_bound G A t d (HT:derives G (Le t A)) (HD:derives G (envelope (exponent t) d)) : derives G (Le d (data A)).
Proof. eapply transitive;[apply extend_right|]. eapply enlarge;[apply monotone;exact HT|exact HD]. Defined.
Definition function_bound G t d (HD:derives G (envelope (exponent t) d)) :
 derives G (envelope (exponent (Succ t)) (unary SAppLeft d)).
Proof. apply ArithmeticNeutralReadbackEnvelope.weak_function;exact HD. Defined.
Definition beta_bound G t : derives G (envelope (exponent t) beta).
Proof.
 eapply enlarge with (e:=ArithmeticHeadReadbackEnvelope.exponent Zero (Succ (Succ Zero))).
 - apply ArithmeticHeadReadbackEnvelope.monotone;do 2 apply successor_monotone;apply zero.
 - apply ArithmeticNeutralReadbackEnvelope.binary_step;
   apply ArithmeticNeutralReadbackEnvelope.unary_step,ArithmeticNeutralReadbackEnvelope.literal.
Defined.
Definition atomic_cover G A Z (HC:derives G (Le (limit A) Z)) : derives G (Le (query AShape [atom TSort]) Z).
Proof. eapply transitive;[|exact HC];eapply transitive;apply extend_right. Defined.
Definition dummy_cover G A Z (HC:derives G (Le (limit A) Z)) : derives G (Le (query NShape [dummy]) Z).
Proof. eapply transitive;[|exact HC];eapply transitive;[apply extend_left|apply extend_right]. Defined.
Definition head_cover G A Z n t d u (HC:derives G (Le (limit A) Z))
 (HN:derives G (Le n A)) (HT:derives G (Le t A)) (HD:derives G (Le d (data A))) (HU:derives G (Le u A)) :
 derives G (Le (query WeakTarget [n;t;d;u]) Z).
Proof.
 eapply transitive;[|eapply transitive;[apply extend_left|exact HC]].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HN|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HT|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HD|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HU|apply reflexive].
Defined.
Definition atomic_shape G Z R m Q A
 (MQ:derives G (ArithmeticNormalizedFacts.model Z R m Q (Succ Z))) (HC:derives G (Le (limit A) Z)) :
 derives G (ArithmeticNormalizedFacts.fact Q (Succ Z) AShape [atom TSort]).
Proof.
 eapply (ArithmeticNormalizedConstruction.instance G a_sort 3 Z R m Q (fun _=>Zero) AShape [atom TSort]);
 [reflexivity|exact MQ| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|eapply atomic_cover;exact HC].
 intros i Hi;cbn in Hi;lia.
Defined.
Definition dummy_shape G Z R m Q A
 (MQ:derives G (ArithmeticNormalizedFacts.model Z R m Q (Succ Z))) (HC:derives G (Le (limit A) Z)) :
 derives G (ArithmeticNormalizedFacts.fact Q (Succ Z) NShape [dummy]).
Proof.
 pose proof (atomic_shape G Z R m Q A MQ HC) as HA.
 eapply (ArithmeticNormalizedConstruction.instance G n_atomic 0 Z R m Q (fun _=>atom TSort) NShape [dummy]);
 [reflexivity|exact MQ| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|eapply dummy_cover;exact HC].
 - intros i Hi;apply reflects;exact (field_bound G Q (Succ Z) (slot AShape) [atom TSort] 0 HA).
 - change (derives G (And (inst (query AShape [atom TSort]) (predicate Q (Succ Z))) (Eq Zero Zero))).
 rewrite predicate_inst;apply and_intro;[exact HA|apply eq_reflexivity].
Defined.
End ArithmeticWeakPruningBounds.
Print Assumptions ArithmeticWeakPruningBounds.beta_bound.
Print Assumptions ArithmeticWeakPruningBounds.dummy_shape.
