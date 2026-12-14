(** Fixed elementary carriers for one integrated forward transition. The output carrier covers both step sources, the forward continuations and scope preservation. Its storage has a syntax-computed tower bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalChoiceBounds ArithmeticPullbackBounds ArithmeticOriginalStepScopeSyntax ArithmeticStandardExtensionBounds ArithmeticStandardChainSyntax ArithmeticFiniteSetActions ArithmeticTermTowerBounds ArithmeticStandardTraceLimits.
Module ArithmeticForwardTransitionBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardTraceLimits.ArithmeticStandardTraceLimits.
Definition align B:=Add B (Add (ArithmeticNormalChoiceBounds.syntax B) (ArithmeticNormalChoiceBounds.limit B)).
Lemma align_rename B f : rename_term f (align B)=align (rename_term f B).
Proof. unfold align,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [rename_term];rewrite ?ArithmeticNormalChoiceBounds.syntax_rename,?ArithmeticNormalChoiceBounds.limit_rename);reflexivity. Qed.
Lemma align_subst B f : subst_term f (align B)=align (subst_term f B).
Proof. unfold align,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [subst_term];rewrite ?ArithmeticNormalChoiceBounds.syntax_subst,?ArithmeticNormalChoiceBounds.limit_subst);reflexivity. Qed.
Definition middle B:=ArithmeticPullbackBounds.limit (align B).
Lemma middle_rename B f : rename_term f (middle B)=middle (rename_term f B).
Proof. unfold middle,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [rename_term];rewrite ?ArithmeticPullbackBounds.limit_rename,?align_rename);reflexivity. Qed.
Lemma middle_subst B f : subst_term f (middle B)=middle (subst_term f B).
Proof. unfold middle,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [subst_term];rewrite ?ArithmeticPullbackBounds.limit_subst,?align_subst);reflexivity. Qed.
Definition scope B:=ArithmeticOriginalStepScopeSyntax.limit (align B) (align B).
Lemma scope_rename B f : rename_term f (scope B)=scope (rename_term f B).
Proof. unfold scope,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [rename_term];rewrite ?ArithmeticOriginalStepScopeSyntax.limit_rename,?align_rename);reflexivity. Qed.
Lemma scope_subst B f : subst_term f (scope B)=scope (subst_term f B).
Proof. unfold scope,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [subst_term];rewrite ?ArithmeticOriginalStepScopeSyntax.limit_subst,?align_subst);reflexivity. Qed.
Definition afinal B:=ArithmeticStandardExtensionBounds.final_common (middle B).
Lemma afinal_rename B f : rename_term f (afinal B)=afinal (rename_term f B).
Proof. unfold afinal,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [rename_term];rewrite ?ArithmeticStandardExtensionBounds.final_common_rename,?middle_rename);reflexivity. Qed.
Lemma afinal_subst B f : subst_term f (afinal B)=afinal (subst_term f B).
Proof. unfold afinal,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [subst_term];rewrite ?ArithmeticStandardExtensionBounds.final_common_subst,?middle_subst);reflexivity. Qed.
Definition nfinal B:=ArithmeticStandardExtensionBounds.final_normal (middle B).
Lemma nfinal_rename B f : rename_term f (nfinal B)=nfinal (rename_term f B).
Proof. unfold nfinal,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [rename_term];rewrite ?ArithmeticStandardExtensionBounds.final_normal_rename,?middle_rename);reflexivity. Qed.
Lemma nfinal_subst B f : subst_term f (nfinal B)=nfinal (subst_term f B).
Proof. unfold nfinal,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [subst_term];rewrite ?ArithmeticStandardExtensionBounds.final_normal_subst,?middle_subst);reflexivity. Qed.
Definition hfinal B:=ArithmeticStandardExtensionBounds.final_path (middle B).
Lemma hfinal_rename B f : rename_term f (hfinal B)=hfinal (rename_term f B).
Proof. unfold hfinal,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [rename_term];rewrite ?ArithmeticStandardExtensionBounds.final_path_rename,?middle_rename);reflexivity. Qed.
Lemma hfinal_subst B f : subst_term f (hfinal B)=hfinal (subst_term f B).
Proof. unfold hfinal,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [subst_term];rewrite ?ArithmeticStandardExtensionBounds.final_path_subst,?middle_subst);reflexivity. Qed.
Definition sfinal B:=ArithmeticStandardExtensionBounds.final_standard (middle B).
Lemma sfinal_rename B f : rename_term f (sfinal B)=sfinal (rename_term f B).
Proof. unfold sfinal,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [rename_term];rewrite ?ArithmeticStandardExtensionBounds.final_standard_rename,?middle_rename);reflexivity. Qed.
Lemma sfinal_subst B f : subst_term f (sfinal B)=sfinal (subst_term f B).
Proof. unfold sfinal,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [subst_term];rewrite ?ArithmeticStandardExtensionBounds.final_standard_subst,?middle_subst);reflexivity. Qed.
Definition target B:=ArithmeticStandardChainSyntax.carrier (Add (align B) (Add (middle B) (scope B))) (afinal B) (nfinal B) (hfinal B) (sfinal B).
Lemma target_rename B f : rename_term f (target B)=target (rename_term f B).
Proof. unfold target,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [rename_term];rewrite ?ArithmeticStandardChainSyntax.carrier_rename,?align_rename,?middle_rename,?scope_rename,?afinal_rename,?nfinal_rename,?hfinal_rename,?sfinal_rename);reflexivity. Qed.
Lemma target_subst B f : subst_term f (target B)=target (subst_term f B).
Proof. unfold target,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [subst_term];rewrite ?ArithmeticStandardChainSyntax.carrier_subst,?align_subst,?middle_subst,?scope_subst,?afinal_subst,?nfinal_subst,?hfinal_subst,?sfinal_subst);reflexivity. Qed.
Definition storage B:=Add (target B) (ArithmeticFiniteSetActions.capacity (Succ (target B))).
Lemma storage_rename B f : rename_term f (storage B)=storage (rename_term f B).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [rename_term];rewrite ?target_rename);reflexivity. Qed.
Lemma storage_subst B f : subst_term f (storage B)=storage (subst_term f B).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [subst_term];rewrite ?target_subst);reflexivity. Qed.
Definition source_in_align G B : derives G (Le (B) (align B)).
Proof. unfold align;sum_cover. Defined.
Definition choice_syntax_in_align G B : derives G (Le (ArithmeticNormalChoiceBounds.syntax B) (align B)).
Proof. unfold align;sum_cover. Defined.
Definition choice_normal_in_align G B : derives G (Le (ArithmeticNormalChoiceBounds.limit B) (align B)).
Proof. unfold align;sum_cover. Defined.
Definition align_in_target G B : derives G (Le (align B) (target B)).
Proof. unfold target;eapply transitive;[|apply ArithmeticStandardChainSyntax.extra];sum_cover. Defined.
Definition middle_in_target G B : derives G (Le (middle B) (target B)).
Proof. unfold target;eapply transitive;[|apply ArithmeticStandardChainSyntax.extra];sum_cover. Defined.
Definition scope_in_target G B : derives G (Le (scope B) (target B)).
Proof. unfold target;eapply transitive;[|apply ArithmeticStandardChainSyntax.extra];sum_cover. Defined.
Definition final_covers G B : derives G (ArithmeticStandardChainSyntax.covers (target B) (afinal B) (nfinal B) (hfinal B) (sfinal B)).
Proof. apply ArithmeticStandardChainSyntax.capacity. Defined.
Definition align_covers G B : derives G (ArithmeticStandardChainSyntax.covers (align B) B B B B).
Proof. unfold ArithmeticStandardChainSyntax.covers;do 3 (apply and_intro;[apply source_in_align|]);apply source_in_align. Defined.
Definition target_covers G B : derives G (ArithmeticStandardChainSyntax.covers (target B) (align B) (align B) (align B) (align B)).
Proof. unfold ArithmeticStandardChainSyntax.covers;do 3 (apply and_intro;[apply align_in_target|]);apply align_in_target. Defined.
Definition fixed_height:=ArithmeticTermTowerBounds.height (storage (Var 0)).
Definition storage_tower G B : derives G (Le (storage B) (ArithmeticTermTowerBounds.iterate fixed_height B)).
Proof. pose proof (ArithmeticTermTowerBounds.expression_bound (storage (Var 0)) G (fun _=>B) B (fun _=>reflexive G B)) as H;rewrite storage_subst in H;exact H. Defined.

End ArithmeticForwardTransitionBounds.
