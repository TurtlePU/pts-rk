(** Construct the exact structural count and derive fixed-model beta contraction from the original redex scope, original Standard path and original Substitute result. Scope, inclusion and output certificates are all internal EA deductions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedContractInput ArithmeticConstructedContractSyntax ArithmeticStandardExtensionSetup ArithmeticStandardExtensionModels ArithmeticStandardContractSyntax ArithmeticStandardBetaContract ArithmeticCountedModelSyntax ArithmeticCountedModelReady ArithmeticCountedModelBounds ArithmeticRawStaticModelSyntax ArithmeticRawSubstitutionStatic ArithmeticModelCarrier ArithmeticScopeViews ArithmeticBetaPrefix ArithmeticTermNodesProgram ArithmeticTermNodesSyntax ArithmeticTermNodesTotality.
Module ArithmeticConstructedContractValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticConstructedContractInput.ArithmeticConstructedContractInput.
Definition prepared G B R N H S n t j A c v b f g (HI:derives G (inputs B R N H S n t j A c v b))
 (HF:derives G (ArithmeticCountedModelSyntax.point B f)) (HG:derives G (ArithmeticStandardExtensionModels.point B f g)) : derives G (ArithmeticStandardExtensionSetup.models B R N H S f g).
Proof. unfold ArithmeticStandardExtensionSetup.models.
 apply and_intro;[exact (original_model G B R N H S n t j A c v b HI)|].
 apply and_intro;[exact (normal_model G B R N H S n t j A c v b HI)|].
 apply and_intro;[exact (head_model G B R N H S n t j A c v b HI)|].
 apply and_intro;[exact (standard_model G B R N H S n t j A c v b HI)|apply and_intro;assumption].
Defined.
Definition substitution G B R N H S n t j A c v b f g (HI:derives G (inputs B R N H S n t j A c v b))
 (HF:derives G (ArithmeticCountedModelSyntax.point B f)) (HG:derives G (ArithmeticStandardExtensionModels.point B f g)) : derives G (fact (f 5) (Succ (sub B)) Substitute [Zero;v;c;b]).
Proof. eapply (ArithmeticModelCarrier.original_fact G B (sub B) R (f 5) Substitute [Zero;v;c;b]);[|exact (original_model G B R N H S n t j A c v b HI)|exact (ArithmeticCountedModelSyntax.model_at G B f 5 ltac:(lia) HF)|exact (target_substitution G B R N H S n t j A c v b HI)].
 eapply transitive;[apply raw_source|exact (ArithmeticRawSubstitutionStatic.source_to_target G (ArithmeticRawStaticModelSyntax.instance (raw B) (f 0) (sub B) (f 1) (f 2) (f 3) (f 4) (f 5)) (ArithmeticCountedModelReady.raw_ready G B f HF))].
Defined.
Definition body_scope G B R N H S n t j A c v b f g (HI:derives G (inputs B R N H S n t j A c v b))
 (HF:derives G (ArithmeticCountedModelSyntax.point B f)) (HG:derives G (ArithmeticStandardExtensionModels.point B f g)) : derives G (fact (f 0) (Succ (raw B)) Scope [Succ n;c]).
Proof.
 pose proof (ArithmeticStandardBetaContract.raw_scope G B R N H S f g n (ArithmeticBetaPrefix.redex A c v) (prepared G B R N H S n t j A c v b f g HI HF HG) (target_scope G B R N H S n t j A c v b HI)) as HS.
 pose proof (ArithmeticCountedModelSyntax.model_at G B f 0 ltac:(lia) HF) as MR.
 pose proof (ArithmeticScopeViews.node_children G AppNode (raw B) (f 0) n (binary TLam A c) v MR HS) as AC.
 eapply and_right;exact (ArithmeticScopeViews.node_children G LamNode (raw B) (f 0) n A c MR (and_left _ _ _ AC)).
Defined.
Definition node_count G B R N H S n t j A c v b f g (HI:derives G (inputs B R N H S n t j A c v b))
 (HF:derives G (ArithmeticCountedModelSyntax.point B f)) (HG:derives G (ArithmeticStandardExtensionModels.point B f g)) : derives G (ArithmeticTermNodesSyntax.result (nodes B) (f 22) c).
Proof. exact (ArithmeticTermNodesTotality.total G (raw B) (f 0) (nodes B) (f 22) (Succ n) c (ArithmeticCountedModelSyntax.model_at G B f 0 ltac:(lia) HF) (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) HF) (reflexive G _) (body_scope G B R N H S n t j A c v b f g HI HF HG)). Defined.
Definition finish G B R N H S n t j A c v b f g z (HI:derives G (inputs B R N H S n t j A c v b))
 (HF:derives G (ArithmeticCountedModelSyntax.point B f)) (HG:derives G (ArithmeticStandardExtensionModels.point B f g))
 (HZ:derives G (ArithmeticTermNodesProgram.fact (nodes B) (f 22) c z)) : derives G (ArithmeticConstructedContractSyntax.package B n t j c b).
Proof.
 eapply (ArithmeticConstructedContractSyntax.introduce G B n t j c b (g 3) (g 4) (g 5) (g 6) (f 22) z).
 - exact (ArithmeticStandardExtensionModels.bound_at G B f g 3 ltac:(lia) HG).
 - exact (ArithmeticStandardExtensionModels.bound_at G B f g 4 ltac:(lia) HG).
 - exact (ArithmeticStandardExtensionModels.bound_at G B f g 5 ltac:(lia) HG).
 - exact (ArithmeticStandardExtensionModels.bound_at G B f g 6 ltac:(lia) HG).
 - exact (ArithmeticCountedModelSyntax.bound_at G B f 22 ltac:(lia) HF).
 - apply reflects;exact (field_bound G (f 22) (Succ (nodes B)) Context [c;z] 1 HZ).
 - unfold ArithmeticConstructedContractSyntax.point.
   apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G B f g 3 ltac:(lia) HG)|].
   apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G B f g 4 ltac:(lia) HG)|].
   apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G B f g 5 ltac:(lia) HG)|].
   apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G B f g 6 ltac:(lia) HG)|].
   apply and_intro;[exact (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) HF)|].
   apply and_intro;[exact HZ|].
   eapply (ArithmeticStandardBetaContract.fixed G B R N H S f g n t j A c v b z);[exact (prepared G B R N H S n t j A c v b f g HI HF HG)|].
   unfold ArithmeticStandardContractSyntax.inputs;apply and_intro;[exact (target_scope G B R N H S n t j A c v b HI)|apply and_intro;[exact (source_path G B R N H S n t j A c v b HI)|apply and_intro;[exact (substitution G B R N H S n t j A c v b f g HI HF HG)|exact HZ]]].
Defined.

End ArithmeticConstructedContractValues.
