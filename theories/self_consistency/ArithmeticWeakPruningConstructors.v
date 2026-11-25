(** Construct the pruned weak beta/function clauses while retaining
+    original raw guards and both annotated endpoints. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticHeadReadbackEnvelope ArithmeticNeutralReadbackEnvelope ArithmeticQuoteSlack ArithmeticNumeralExponent ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticExponentLaws ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticWeakReadbackConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticWeakPruningBounds.
From PTSrk.SelfConsistency Require Import ArithmeticWeakPruningSyntax.
Module ArithmeticWeakPruningConstructors.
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
Import ArithmeticWeakPruningBounds.ArithmeticWeakPruningBounds.
Import ArithmeticWeakPruningSyntax.ArithmeticWeakPruningSyntax.
Definition beta G Z R m Q A n a b x u
 (MQ:derives G (ArithmeticNormalizedFacts.model Z R m Q (Succ Z)))
 (HC:derives G (Le (limit A) Z))
 (HB:derives G (fields A n (binary TApp (binary TLam a b) x) u))
 (SA:derives G (ArithmeticCheckerFacts.fact R m Scope [n;a]))
 (SB:derives G (ArithmeticCheckerFacts.fact R m Scope [Succ n;b]))
 (SX:derives G (ArithmeticCheckerFacts.fact R m Scope [n;x]))
 (SUB:derives G (ArithmeticCheckerFacts.fact R m Substitute [Zero;x;b;u]))
 (SU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u])) :
 derives G (result Z Q A n (binary TApp (binary TLam a b) x) u).
Proof.
 pose proof (dummy_shape G Z R m Q A MQ HC) as SH.
 pose proof (beta_bound G (binary TApp (binary TLam a b) x)) as EH.
 eapply (introduce G Z Q A n (binary TApp (binary TLam a b) x) u ArithmeticWeakPruningBounds.beta);
 [eapply and_left;eapply and_right;exact HB|exact EH|].
 eapply ArithmeticWeakReadbackConstructors.beta;
 [exact MQ|exact SH|exact SH|exact SA|exact SB|exact SX|exact SUB|exact SU|].
 eapply head_cover;[exact HC|eapply and_left;exact HB|eapply and_left;eapply and_right;exact HB| |do 2 eapply and_right;exact HB].
 eapply code_bound;[eapply and_left;eapply and_right;exact HB|exact EH].
Defined.
Definition function_witness G Z R m Q A n f a g w
 (MQ:derives G (ArithmeticNormalizedFacts.model Z R m Q (Succ Z)))
 (HC:derives G (Le (limit A) Z))
 (HB:derives G (fields A n (binary TApp f a) (binary TApp g a)))
 (SA:derives G (ArithmeticCheckerFacts.fact R m Scope [n;a]))
 (HW:derives G (witness Z Q n f g w)) :
 derives G (result Z Q A n (binary TApp f a) (binary TApp g a)).
Proof.
 assert (EH:derives G (envelope (exponent (binary TApp f a)) (unary SAppLeft w))).
 { eapply enlarge;[apply monotone,first_bound|apply function_bound;eapply and_left;exact HW]. }
 eapply (introduce G Z Q A n (binary TApp f a) (binary TApp g a) (unary SAppLeft w));
 [eapply and_left;eapply and_right;exact HB|exact EH|].
 eapply ArithmeticWeakReadbackConstructors.function;[exact MQ|eapply and_right;exact HW|exact SA|].
 eapply head_cover;[exact HC|eapply and_left;exact HB|eapply and_left;eapply and_right;exact HB| |do 2 eapply and_right;exact HB].
 eapply code_bound;[eapply and_left;eapply and_right;exact HB|exact EH].
Defined.
Definition function G Z R m Q A n f a g
 (MQ:derives G (ArithmeticNormalizedFacts.model Z R m Q (Succ Z)))
 (HC:derives G (Le (limit A) Z))
 (HB:derives G (fields A n (binary TApp f a) (binary TApp g a)))
 (SA:derives G (ArithmeticCheckerFacts.fact R m Scope [n;a]))
 (HR:derives G (result Z Q A n f g)) :
 derives G (result Z Q A n (binary TApp f a) (binary TApp g a)).
Proof.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite fields_rename in PB;cbn [rename_term] in PB;rewrite !binary_rename in PB.
 pose proof (renaming _ _ Datatypes.S SA) as PA;rewrite ArithmeticCheckerFacts.fact_rename in PA;cbn [map rename_term] in PA.
 unfold result in HR;eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite result_rename,!binary_rename.
 eapply (function_witness _ (shift_term Z) (shift_term R) (shift_term m) (shift_term Q)
 (shift_term A) (shift_term n) (shift_term f) (shift_term a) (shift_term g) (Var 0));
 [relax PQ|relax PC|relax PB|relax PA|eapply and_right;apply here].
Defined.
End ArithmeticWeakPruningConstructors.
Print Assumptions ArithmeticWeakPruningConstructors.beta.
Print Assumptions ArithmeticWeakPruningConstructors.function.
