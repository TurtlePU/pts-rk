(** Construct the source beta result and its Standard continuation by the existing counted substitution theorem. Actual raw scopes, substitution witnesses, output normal step and the structural budget are all internally derived; no source substitution or normalization oracle remains. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackBounds ArithmeticPullbackExport ArithmeticPullbackBetaWeak ArithmeticPullbackBudget ArithmeticPositivePullbackSyntax ArithmeticStandardExtensionSetup ArithmeticStandardBetaInput ArithmeticStandardBetaTransport ArithmeticBetaPrefix ArithmeticNormalStepProgram ArithmeticAfterStepSyntax ArithmeticStandardBoundedPrefix ArithmeticCountedModelBounds ArithmeticCountedModelSyntax ArithmeticCountedStandardSubstitution ArithmeticCountedStandardCarrier ArithmeticHeadSubstitutionOperations ArithmeticTermNodesPositive.
Module ArithmeticPullbackBetaValue.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition with_substitution G B R N H S f g C U V L E h k Q n t funterm ann body arg c v h0 hf i l z b u p e a
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MC:derives G (ArithmeticStandardExtensionSetup.models C U V L E h k))
 (BC:derives G (Le (ArithmeticPullbackBounds.seed B) C))
 (MQ:derives G (ArithmeticNormalStepProgram.model C V (Succ C) Q))
 (HI:derives G (ArithmeticStandardBetaInput.inputs B H S f n t funterm ann body arg c v h0 hf i l z b))
 (HP:derives G (Le z p)) (HE:derives G (Le (Add i l) e))
 (HA:derives G (fact (f 5) (Succ (ArithmeticCountedModelBounds.sub B)) Substitute [Zero;arg;body;a])) : derives G (ArithmeticPositivePullbackSyntax.result (ArithmeticPullbackBounds.seed B) C Q (k 6) n (ArithmeticBetaPrefix.redex ann body arg) u b p e).
Proof.
 pose proof (ArithmeticStandardExtensionSetup.counted_ready G B R N H S f g MB) as READY.
 pose proof (ArithmeticStandardBetaTransport.source_argument_scope G B R N H S f g n t funterm ann body arg c v h0 hf i l z b MB HI) as SA.
 pose proof (ArithmeticStandardBetaTransport.source_body_scope G B R N H S f g n t funterm ann body arg c v h0 hf i l z b MB HI) as SB.
 pose proof (ArithmeticStandardBetaInput.annotation_scope G B H S f n t funterm ann body arg c v h0 hf i l z b HI) as SC.
 pose proof (ArithmeticStandardBetaInput.node_count G B H S f n t funterm ann body arg c v h0 hf i l z b HI) as HZ.
 assert (BA:derives G (Le a (ArithmeticCountedModelBounds.sub B))) by
 (apply reflects;exact (field_bound G (f 5) (Succ (ArithmeticCountedModelBounds.sub B)) Substitute [Zero;arg;body;a] 3 HA)).
 eapply (ArithmeticPositivePullbackSyntax.introduce _ _ _ _ _ _ _ _ _ _ _ a).
 - eapply transitive;[exact BA|eapply transitive;[apply ArithmeticPullbackBounds.substitution_seed|exact BC]].
 - unfold ArithmeticPositivePullbackSyntax.point;apply and_intro;[apply ArithmeticPullbackBounds.substitution;exact BA|apply and_intro].
   + eapply ArithmeticPullbackBetaWeak.normal_step;[exact MB|exact MC|exact BC|exact MQ|exact SC|exact SB|exact SA|exact HA| | | |].
     * apply reflects;exact (field_bound G H (Succ B) Context [n;t;h0;binary TApp funterm arg] 0 (ArithmeticStandardBetaInput.outer_head G B H S f n t funterm ann body arg c v h0 hf i l z b HI)).
     * eapply transitive;[apply forget_successor,first_bound|apply reflects;exact (field_bound G H (Succ B) Context [n;funterm;hf;binary TLam ann body] 3 (ArithmeticStandardBetaInput.function_head G B H S f n t funterm ann body arg c v h0 hf i l z b HI))].
     * eapply transitive;[apply forget_successor,second_bound|apply reflects;exact (field_bound G H (Succ B) Context [n;funterm;hf;binary TLam ann body] 3 (ArithmeticStandardBetaInput.function_head G B H S f n t funterm ann body arg c v h0 hf i l z b HI))].
     * apply reflects;exact (field_bound G S (Succ B) Context [n;arg;l;v] 1 (ArithmeticStandardBetaInput.argument_path G B H S f n t funterm ann body arg c v h0 hf i l z b HI)).
   + unfold ArithmeticAfterStepSyntax.result;eapply ArithmeticStandardBoundedPrefix.enlarge.
     * exact (ArithmeticPullbackBudget.beta G i l z p e (ArithmeticTermNodesPositive.positive G (ArithmeticCountedModelBounds.nodes B) (f 22) c z (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) (ArithmeticStandardExtensionSetup.counted G B R N H S f g MB)) HZ) HP HE).
     * eapply (ArithmeticPullbackExport.bounded G B R N H S f g C U V L E h k n a b _);[exact MB|exact MC|exact BC|].
       exact (ArithmeticCountedStandardSubstitution.original_transport G (ArithmeticStandardExtensionSetup.instance B R N H S f g) n Zero arg v l body i c z a b READY (ArithmeticOrderDeductions.zero G n) SA
       (ArithmeticStandardBetaInput.argument_scope G B H S f n t funterm ann body arg c v h0 hf i l z b HI)
       (ArithmeticStandardBetaInput.argument_path G B H S f n t funterm ann body arg c v h0 hf i l z b HI)
       (ArithmeticStandardBetaInput.body_scope G B H S f n t funterm ann body arg c v h0 hf i l z b HI)
       (ArithmeticStandardBetaInput.body_path G B H S f n t funterm ann body arg c v h0 hf i l z b HI) HZ HA
       (ArithmeticStandardBetaInput.target_substitution G B H S f n t funterm ann body arg c v h0 hf i l z b HI)).
Defined.
Definition fixed G B R N H S f g C U V L E h k Q n t funterm ann body arg c v h0 hf i l z b u p e
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MC:derives G (ArithmeticStandardExtensionSetup.models C U V L E h k))
 (BC:derives G (Le (ArithmeticPullbackBounds.seed B) C))
 (MQ:derives G (ArithmeticNormalStepProgram.model C V (Succ C) Q))
 (HI:derives G (ArithmeticStandardBetaInput.inputs B H S f n t funterm ann body arg c v h0 hf i l z b))
 (HP:derives G (Le z p)) (HE:derives G (Le (Add i l) e)) : derives G (ArithmeticPositivePullbackSyntax.result (ArithmeticPullbackBounds.seed B) C Q (k 6) n (ArithmeticBetaPrefix.redex ann body arg) u b p e).
Proof.
 pose proof (ArithmeticStandardBetaTransport.left_substitution G B R N H S f g n t funterm ann body arg c v h0 hf i l z b MB HI) as HX.
 pose proof (renaming _ _ Datatypes.S MB) as PMB;rewrite ArithmeticStandardExtensionSetup.models_rename in PMB;cbn [rename_formula rename_term] in PMB.
 pose proof (renaming _ _ Datatypes.S MC) as PMC;rewrite ArithmeticStandardExtensionSetup.models_rename in PMC;cbn [rename_formula rename_term] in PMC.
 pose proof (renaming _ _ Datatypes.S BC) as PBC;cbn [rename_formula rename_term] in PBC. rewrite ArithmeticPullbackBounds.seed_rename in PBC.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_formula rename_term] in PMQ.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite ArithmeticStandardBetaInput.inputs_rename in PHI;cbn [rename_formula rename_term] in PHI.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;cbn [rename_formula rename_term] in PHP.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;cbn [rename_formula rename_term] in PHE.
 unfold ArithmeticCountedStandardCarrier.intermediate,ArithmeticHeadSubstitutionOperations.intermediate in HX.
 change (derives G (BEx (ArithmeticCountedModelBounds.sub B) (fact (shift_term (f 5)) (Succ (shift_term (ArithmeticCountedModelBounds.sub B))) Substitute [Zero;shift_term arg;shift_term body;Var 0]))) in HX.
 unfold shift_term in HX;rewrite ArithmeticCountedModelBounds.sub_rename in HX;eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite ArithmeticPositivePullbackSyntax.result_rename,ArithmeticPullbackBounds.seed_rename,ArithmeticBetaPrefix.redex_rename.
 eapply (with_substitution _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (fun x=>shift_term (f x)) (fun x=>shift_term (g x)) (shift_term C) (shift_term U) (shift_term V) (shift_term L) (shift_term E) (fun x=>shift_term (h x)) (fun x=>shift_term (k x)) (shift_term Q) (shift_term n) (shift_term t) (shift_term funterm) (shift_term ann) (shift_term body) (shift_term arg) (shift_term c) (shift_term v) (shift_term h0) (shift_term hf) (shift_term i) (shift_term l) (shift_term z) (shift_term b) (shift_term u) (shift_term p) (shift_term e) (Var 0));[apply under;exact PMB|apply under;exact PMC|apply under;exact PBC|apply under;exact PMQ|apply under;exact PHI|apply under;exact PHP|apply under;exact PHE|eapply and_right;apply here].
Defined.

End ArithmeticPullbackBetaValue.
