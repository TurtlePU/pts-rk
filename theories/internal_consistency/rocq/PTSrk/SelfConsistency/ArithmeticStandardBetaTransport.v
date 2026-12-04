(** Beta-ready transport with all intermediate substitution, source scopes, head application and numerical query bounds derived internally. The common model sequence is fixed and the actual structural charge is retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardExtensionSetup ArithmeticStandardExtensionBounds ArithmeticStandardBetaInput ArithmeticStandardBetaBounds ArithmeticStandardBetaReady ArithmeticStandardBoundedPrefix ArithmeticStandardExtensionBudget ArithmeticCountedModelBounds ArithmeticCountedSubstitutionSetup ArithmeticCountedSubstitutionModels ArithmeticCountedStandardCarrier ArithmeticCountedReplacementOperations ArithmeticHeadSubstitutionOperations ArithmeticHeadSubstitutionSetup ArithmeticCountedModelInstance ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticTermNodesProgram.
Module ArithmeticStandardBetaTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticStandardExtensionBounds.ArithmeticStandardExtensionBounds ArithmeticStandardExtensionSetup.ArithmeticStandardExtensionSetup ArithmeticStandardBetaInput.ArithmeticStandardBetaInput.
Definition source_argument_scope G B R N H S f g n t funterm ann body arg c v h hf i l z b
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs B H S f n t funterm ann body arg c v h hf i l z b)) : derives G (fact (f 0) (Succ (raw B)) Scope [n;arg]).
Proof. exact (ArithmeticCountedSubstitutionModels.source_scope G (instance B R N H S f g) n arg l v (counted_ready G B R N H S f g HM) (argument_path G B H S f n t funterm ann body arg c v h hf i l z b HI) (argument_scope G B H S f n t funterm ann body arg c v h hf i l z b HI)). Defined.
Definition source_body_scope G B R N H S f g n t funterm ann body arg c v h hf i l z b
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs B H S f n t funterm ann body arg c v h hf i l z b)) : derives G (fact (f 0) (Succ (raw B)) Scope [(Succ n);body]).
Proof. exact (ArithmeticCountedSubstitutionModels.source_scope G (instance B R N H S f g) (Succ n) body i c (counted_ready G B R N H S f g HM) (body_path G B H S f n t funterm ann body arg c v h hf i l z b HI) (body_scope G B H S f n t funterm ann body arg c v h hf i l z b HI)). Defined.
Definition left_substitution G B R N H S f g n t funterm ann body arg c v h hf i l z b
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs B H S f n t funterm ann body arg c v h hf i l z b)) :
 derives G (ArithmeticCountedStandardCarrier.intermediate (instance B R N H S f g) Zero arg body).
Proof. eapply (ArithmeticCountedStandardCarrier.new_substitution G (instance B R N H S f g) n Zero arg v l body).
 - exact (counted_ready G B R N H S f g HM).
 - apply ArithmeticOrderDeductions.zero.
 - exact (ArithmeticCountedReplacementOperations.original G (instance B R N H S f g) n arg v l (counted_ready G B R N H S f g HM) (source_argument_scope G B R N H S f g n t funterm ann body arg c v h hf i l z b HM HI) (argument_scope G B H S f n t funterm ann body arg c v h hf i l z b HI) (argument_path G B H S f n t funterm ann body arg c v h hf i l z b HI)).
 - exact (source_body_scope G B R N H S f g n t funterm ann body arg c v h hf i l z b HM HI).
Defined.
Definition with_output G B R N H S f g n t funterm ann body arg c v h hf i l z b a
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs B H S f n t funterm ann body arg c v h hf i l z b))
 (HA:derives G (fact (f 5) (Succ (sub B)) Substitute [Zero;arg;body;a])) :
 derives G (ArithmeticStandardBoundedPrefix.result (final_standard B) (g 6) n t b (ArithmeticStandardExtensionBudget.beta_charge h hf i l z)).
Proof.
 pose proof (outer_head G B H S f n t funterm ann body arg c v h hf i l z b HI) as H0.
 pose proof (function_head G B H S f n t funterm ann body arg c v h hf i l z b HI) as H1.
 pose proof (body_path G B H S f n t funterm ann body arg c v h hf i l z b HI) as PB.
 pose proof (argument_path G B H S f n t funterm ann body arg c v h hf i l z b HI) as PU.
 pose proof (node_count G B H S f n t funterm ann body arg c v h hf i l z b HI) as HZ.
 assert (BN:derives G (Le n B)) by (apply reflects;exact (field_bound G H (Succ B) Context [n;t;h;binary TApp funterm arg] 0 H0)).
 assert (BL:derives G (Le (binary TLam ann body) B)) by (apply reflects;exact (field_bound G H (Succ B) Context [n;funterm;hf;binary TLam ann body] 3 H1)).
 assert (BANN:derives G (Le ann B)) by (eapply transitive;[apply forget_successor,first_bound|exact BL]).
 assert (BBODY:derives G (Le body B)) by (eapply transitive;[apply forget_successor,second_bound|exact BL]).
 assert (BARG:derives G (Le arg B)) by (apply reflects;exact (field_bound G S (Succ B) Context [n;arg;l;v] 1 PU)).
 assert (BA:derives G (Le a (sub B))) by (apply reflects;exact (field_bound G (f 5) (Succ (sub B)) Substitute [Zero;arg;body;a] 3 HA)).
 eapply (ArithmeticStandardBetaReady.with_function_prefix G (instance B R N H S f g) n t funterm ann body arg c v h hf i l z a b).
 - exact (counted_ready G B R N H S f g HM).
 - apply common_raw.
 - apply common_scopes.
 - exact (annotation_scope G B H S f n t funterm ann body arg c v h hf i l z b HI).
 - exact (source_argument_scope G B R N H S f g n t funterm ann body arg c v h hf i l z b HM HI).
 - exact (argument_scope G B H S f n t funterm ann body arg c v h hf i l z b HI).
 - exact PU.
 - exact (body_scope G B H S f n t funterm ann body arg c v h hf i l z b HI).
 - exact PB.
 - exact HZ.
 - exact HA.
 - exact (target_substitution G B H S f n t funterm ann body arg c v h hf i l z b HI).
 - exact (final_head G B R N H S f g n t h (binary TApp funterm arg) HM H0).
 - exact (application_head G B R N H S f g n funterm hf (binary TLam ann body) arg HM H1 (source_argument_scope G B R N H S f g n t funterm ann body arg c v h hf i l z b HM HI)).
 - apply atomic_shape_bound.
 - apply normal_shape_bound.
 - exact (ArithmeticStandardBetaBounds.weak_bound G B n ann body arg a BN BANN BBODY BARG BA).
 - exact (ArithmeticStandardBetaBounds.zero_head_bound G B n a BN BA).
 - exact (ArithmeticStandardBetaBounds.beta_head_bound G B n ann body arg a BN BANN BBODY BARG BA).
 - apply ArithmeticStandardBetaBounds.charge_bound;apply reflects;
   first [exact (field_bound G H (Succ B) Context [n;t;h;binary TApp funterm arg] 2 H0)
   |exact (field_bound G H (Succ B) Context [n;funterm;hf;binary TLam ann body] 2 H1)
   |exact (field_bound G S (Succ B) Context [Succ n;body;i;c] 2 PB)
   |exact (field_bound G S (Succ B) Context [n;arg;l;v] 2 PU)
   |exact (field_bound G (f 22) (Succ (nodes B)) Context [c;z] 1 HZ)].
Defined.
Definition fixed G B R N H S f g n t funterm ann body arg c v h hf i l z b
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs B H S f n t funterm ann body arg c v h hf i l z b)) :
 derives G (ArithmeticStandardBoundedPrefix.result (final_standard B) (g 6) n t b (ArithmeticStandardExtensionBudget.beta_charge h hf i l z)).
Proof.
 pose proof (left_substitution G B R N H S f g n t funterm ann body arg c v h hf i l z b HM HI) as V.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 unfold ArithmeticCountedStandardCarrier.intermediate,ArithmeticHeadSubstitutionOperations.intermediate in V.
 change (derives G (BEx (sub B) (fact (shift_term (f 5)) (Succ (shift_term (sub B))) Substitute [Zero;shift_term arg;shift_term body;Var 0]))) in V.
 unfold shift_term in V;rewrite sub_rename in V;eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite ArithmeticStandardBoundedPrefix.result_rename,final_standard_rename.
 eapply (with_output _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (fun k=>shift_term (f k)) (fun k=>shift_term (g k)) (shift_term n) (shift_term t) (shift_term funterm) (shift_term ann) (shift_term body) (shift_term arg) (shift_term c) (shift_term v) (shift_term h) (shift_term hf) (shift_term i) (shift_term l) (shift_term z) (shift_term b) (Var 0));[apply under;exact PM|apply under;exact PI|eapply and_right;apply here].
Defined.

End ArithmeticStandardBetaTransport.
