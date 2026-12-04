(** Align literal clause arguments with the original pullback input and result. WeakTarget supplies both a same-carrier normal step and its non-lambda guard; their smaller query bounds are derived arithmetically. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackInput ArithmeticPullbackSyntax ArithmeticNormalStepProgram ArithmeticNormalStepConstructors ArithmeticOriginalStepProgram ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHeadNonLambda ArithmeticStepBridgeBounds ArithmeticPairDeductions ArithmeticStructuralCallBounds.
Module ArithmeticPullbackAlignment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Definition equal_n G B R S X T n t j u v z w (HE:derives G (Eq n w)) (HI:derives G (ArithmeticPullbackInput.inputs B R S X T n t j u v z)) : derives G (ArithmeticPullbackInput.inputs B R S X T w t j u v z).
Proof. pose proof (eq_subst G n w (ArithmeticPullbackInput.inputs (shift_term B) (shift_term R) (shift_term S) (shift_term X) (shift_term T) (Var 0) (shift_term t) (shift_term j) (shift_term u) (shift_term v) (shift_term z))) as HH.
 unfold inst in HH;rewrite !ArithmeticPullbackInput.inputs_subst,!instantiate_shift_term in HH;cbn [subst_term replace_zero] in HH;exact (HH HE HI). Defined.
Definition equal_u G B R S X T n t j u v z w (HE:derives G (Eq u w)) (HI:derives G (ArithmeticPullbackInput.inputs B R S X T n t j u v z)) : derives G (ArithmeticPullbackInput.inputs B R S X T n t j w v z).
Proof. pose proof (eq_subst G u w (ArithmeticPullbackInput.inputs (shift_term B) (shift_term R) (shift_term S) (shift_term X) (shift_term T) (shift_term n) (shift_term t) (shift_term j) (Var 0) (shift_term v) (shift_term z))) as HH.
 unfold inst in HH;rewrite !ArithmeticPullbackInput.inputs_subst,!instantiate_shift_term in HH;cbn [subst_term replace_zero] in HH;exact (HH HE HI). Defined.
Definition equal_v G B R S X T n t j u v z w (HE:derives G (Eq v w)) (HI:derives G (ArithmeticPullbackInput.inputs B R S X T n t j u v z)) : derives G (ArithmeticPullbackInput.inputs B R S X T n t j u w z).
Proof. pose proof (eq_subst G v w (ArithmeticPullbackInput.inputs (shift_term B) (shift_term R) (shift_term S) (shift_term X) (shift_term T) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (Var 0) (shift_term z))) as HH.
 unfold inst in HH;rewrite !ArithmeticPullbackInput.inputs_subst,!instantiate_shift_term in HH;cbn [subst_term replace_zero] in HH;exact (HH HE HI). Defined.

Definition inputs G B R S X T n t j u v z m a b
 (HN:derives G (Eq n m)) (HU:derives G (Eq u a)) (HV:derives G (Eq v b))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X T n t j u v z)) : derives G (ArithmeticPullbackInput.inputs B R S X T m t j a b z).
Proof. eapply equal_v;[exact HV|eapply equal_u;[exact HU|eapply equal_n;[exact HN|exact HI]]]. Defined.
Definition result G B Q D n t u v z j m a b
 (HN:derives G (Eq n m)) (HU:derives G (Eq u a)) (HV:derives G (Eq v b))
 (HI:derives G (ArithmeticPullbackSyntax.result B Q D n t u v z j)) : derives G (ArithmeticPullbackSyntax.result B Q D m t a b z j).
Proof. eapply ArithmeticPullbackSyntax.equal_v;[exact HV|eapply ArithmeticPullbackSyntax.equal_u;[exact HU|eapply ArithmeticPullbackSyntax.equal_n;[exact HN|exact HI]]]. Defined.
Definition nonlambda_query G n t u : derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.NonLambda [t]) (ArithmeticOriginalStepProgram.query n t u)).
Proof.
 apply pair_monotone;[change (derives G (Le (Succ Zero) (Succ (Succ (Succ Zero)))));do 2 apply successor_right;apply reflexive|].
 eapply transitive;[apply pair_monotone;[apply reflexive|apply ArithmeticOrderDeductions.zero]|apply forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition weak_step G B N X n t d u
 (MX:derives G (ArithmeticNormalStepProgram.model B N (Succ B) X))
 (HW:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])) :
 derives G (ArithmeticNormalStepProgram.fact B X ArithmeticNormalStepProgram.Step [n;t;u]).
Proof. eapply ArithmeticNormalStepConstructors.weak;[exact MX|exact HW|apply reflects;exact (field_bound G N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;u] 2 HW)|exact (ArithmeticStepBridgeBounds.weak_bound G B N n t d u HW)]. Defined.
Definition weak_guard G B R N X n t d u
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ B) N (Succ B)))
 (MX:derives G (ArithmeticNormalStepProgram.model B N (Succ B) X))
 (HW:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])) :
 derives G (ArithmeticNormalStepProgram.fact B X ArithmeticNormalStepProgram.NonLambda [t]).
Proof. eapply ArithmeticHeadNonLambda.weak_source;[exact MN|exact MX|exact HW|].
 eapply transitive;[apply nonlambda_query|exact (ArithmeticStepBridgeBounds.weak_bound G B N n t d u HW)]. Defined.

End ArithmeticPullbackAlignment.
