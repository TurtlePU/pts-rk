(** Construct positive bounded structural counts at both leaves and all three annotated binary nodes. All existential child counts are eliminated in EA; no semantic size oracle is used. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticTermNodesProgram ArithmeticTermNodesBounds ArithmeticTermNodesSyntax ArithmeticScopeConstructors.
Module ArithmeticTermNodesConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticTermNodesBounds.ArithmeticTermNodesBounds ArithmeticTermNodesSyntax.ArithmeticTermNodesSyntax ArithmeticScopeConstructors.ArithmeticScopeConstructors.

Definition value V H t s:=And (Le s t) (And (Le (Succ Zero) s) (ArithmeticTermNodesProgram.fact V H t s)).
Lemma value_rename V H t s f : rename_formula f (value V H t s)=value (rename_term f V) (rename_term f H) (rename_term f t) (rename_term f s).
Proof. unfold value;cbn [rename_formula];rewrite ArithmeticTermNodesProgram.fact_rename;reflexivity. Qed.
Definition node_values G W V H q a b i j
 (HM:derives G (ArithmeticTermNodesProgram.model V H))
 (HC:derives G (Le (limit W) V)) (HT:derives G (Le (binary (tag q) a b) W))
 (HA:derives G (value V H a i)) (HB:derives G (value V H b j)) : derives G (result V H (binary (tag q) a b)).
Proof.
 assert (BN:derives G (Le (Succ (Add i j)) (binary (tag q) a b))).
 { eapply transitive;[apply successor_monotone,ArithmeticAdditionOrder.monotone;[eapply and_left;exact HA|eapply and_left;exact HB]|apply binary_sum]. }
 eapply introduce;[exact BN|apply successor_monotone,ArithmeticOrderDeductions.zero|].
 eapply ArithmeticTermNodesProgram.node;[exact HM|eapply and_right;eapply and_right;exact HA|eapply and_right;eapply and_right;exact HB|].
 eapply query_bound;[exact HC|exact HT|exact BN].
Defined.

Definition node_left G W V H q a b i
 (HM:derives G (ArithmeticTermNodesProgram.model V H))
 (HC:derives G (Le (limit W) V)) (HT:derives G (Le (binary (tag q) a b) W))
 (HA:derives G (value V H a i)) (HB:derives G (result V H b)) : derives G (result V H (binary (tag q) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;cbn [rename_formula] in PHM;rewrite ArithmeticTermNodesProgram.model_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC;cbn [rename_term] in PHC.
 pose proof (renaming _ _ Datatypes.S HT) as PHT;cbn [rename_formula] in PHT;rewrite binary_rename in PHT;cbn [rename_term] in PHT.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;cbn [rename_formula] in PHA;rewrite value_rename in PHA;cbn [rename_term] in PHA.

 eapply ex_elim;[exact HB|].
 unfold shift_formula;rewrite result_rename,binary_rename;cbn [rename_term].
 eapply (node_values _ _ _ _ q);[apply under;exact PHM|apply under;exact PHC|apply under;exact PHT|apply under;exact PHA|apply here].
Defined.
Definition node_result G W V H q a b
 (HM:derives G (ArithmeticTermNodesProgram.model V H))
 (HC:derives G (Le (limit W) V)) (HT:derives G (Le (binary (tag q) a b) W))
 (HA:derives G (result V H a)) (HB:derives G (result V H b)) : derives G (result V H (binary (tag q) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;cbn [rename_formula] in PHM;rewrite ArithmeticTermNodesProgram.model_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC;cbn [rename_term] in PHC.
 pose proof (renaming _ _ Datatypes.S HT) as PHT;cbn [rename_formula] in PHT;rewrite binary_rename in PHT;cbn [rename_term] in PHT.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula] in PHB;rewrite result_rename in PHB;cbn [rename_term] in PHB.

 eapply ex_elim;[exact HA|].
 unfold shift_formula;rewrite result_rename,binary_rename;cbn [rename_term].
 eapply (node_left _ _ _ _ q);[apply under;exact PHM|apply under;exact PHC|apply under;exact PHT|apply here|apply under;exact PHB].
Defined.
Definition leaf G W T V H variable n a
 (HM:derives G (ArithmeticTermNodesProgram.model V H))
 (HC:derives G (Le (limit W) V))
 (HF:derives G (fact T (Succ W) Scope [n;unary (leaf_tag variable) a])) :
 derives G (result V H (unary (leaf_tag variable) a)).
Proof.
 eapply introduce;[apply leaf_positive|apply reflexive|].
 eapply ArithmeticTermNodesProgram.leaf;[exact HM|eapply query_bound;[exact HC| |apply leaf_positive]].
 apply reflects;exact (field_bound G T (Succ W) Scope [n;unary (leaf_tag variable) a] 1 HF).
Defined.
Definition node G W T V H q n a b
 (HM:derives G (ArithmeticTermNodesProgram.model V H))
 (HC:derives G (Le (limit W) V))
 (HF:derives G (fact T (Succ W) Scope [n;binary (tag q) a b]))
 (HA:derives G (result V H a)) (HB:derives G (result V H b)) : derives G (result V H (binary (tag q) a b)).
Proof.
 eapply node_result;[exact HM|exact HC| |exact HA|exact HB].
 apply reflects;exact (field_bound G T (Succ W) Scope [n;binary (tag q) a b] 1 HF).
Defined.

End ArithmeticTermNodesConstructors.
