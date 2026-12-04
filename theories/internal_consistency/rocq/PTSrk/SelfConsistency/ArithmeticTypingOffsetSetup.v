(** Fixed-model assumptions for the joint direct-offset typing induction.
    Every premise is a literal bounded model or a numerical capacity. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticCallSyntax ArithmeticTypingOffsetParameters ArithmeticStandardOffsetSetup ArithmeticOffsetReadback
 ArithmeticOffsetReadbackBudget ArithmeticOffsetContextSyntax ArithmeticOffsetContextSetup ArithmeticOffsetContextConstructors
 ArithmeticOffsetContextCoding ArithmeticScopeCarrier ArithmeticReadbackScopeBounds ArithmeticNormalCarrier
 ArithmeticOffsetSubstitutionSetup ArithmeticNormalOffsetTransfer ArithmeticContextInsertionBounds ArithmeticOffsetContextData.
Module ArithmeticTypingOffsetSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Definition conditions P:=
 And (ArithmeticStandardOffsetSetup.conditions (standards P)) (And (ArithmeticOffsetReadback.preconditions (standards P)) (And (model (src_bound P) (src_original P) (Succ (src_bound P))) (And (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))) (And (ArithmeticOffsetContextSyntax.model (contexts P) (insert_table P) (Succ (context_bound P))) (And (ArithmeticOffsetContextSetup.conditions (contexts P)) (And (ArithmeticOffsetContextConstructors.room (contexts P)) (And (ArithmeticOffsetContextCoding.capacities (contexts P)) (And (ArithmeticNormalizedFacts.model (out_aux_bound P) (out_original P) (Succ (out_bound P)) (out_aux P) (Succ (out_aux_bound P))) (And (Le (ArithmeticScopeCarrier.scope_limit (Add (src_bound P) (src_bound P))) (scope_bound P)) (And (Le (ArithmeticReadbackScopeBounds.limit (src_bound P) (src_bound P)) (scope_bound P)) (And (Le (ArithmeticNormalCarrier.limit (src_bound P)) (ArithmeticStandardOffsetSetup.src_bound (standards P))) (And (Le (amount P) (ArithmeticStandardOffsetSetup.src_bound (standards P))) (And (Le (offset_bound P) (context_bound P)) (And (Le (ArithmeticOffsetSubstitutionSetup.target_bound (substitutions P)) (out_bound P)) (And (Le (ArithmeticNormalOffsetTransfer.syntax_bound (offset_bound P)) (out_bound P)) (And (Le (ArithmeticNormalOffsetTransfer.normal_bound (offset_bound P)) (out_aux_bound P)) (And (Le (ArithmeticOffsetReadbackBudget.uniform (standards P)) (out_bound P)) (And (Le (ArithmeticOffsetReadbackBudget.uniform (standards P)) (out_aux_bound P)) (And (Le (out_bound P) (out_aux_bound P)) (And (Le (query Typing [context_bound P;context_bound P;context_bound P;context_bound P]) (out_aux_bound P)) (And (Le (query Wf [context_bound P;context_bound P]) (out_aux_bound P)) (Eq Zero Zero)))))))))))))))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof.
 unfold conditions,ArithmeticOffsetContextConstructors.room;cbn [rename_formula].
 rewrite ArithmeticStandardOffsetSetup.conditions_rename,ArithmeticOffsetReadback.preconditions_rename,
 !model_rename,!ArithmeticNormalizedFacts.model_rename,ArithmeticOffsetContextSyntax.model_rename,
 ArithmeticOffsetContextSetup.conditions_rename,ArithmeticOffsetContextCoding.capacities_rename,
 ArithmeticContextInsertionBounds.limit_rename,ArithmeticScopeCarrier.scope_limit_rename,
 ArithmeticReadbackScopeBounds.limit_rename,ArithmeticNormalCarrier.limit_rename,
 ArithmeticNormalOffsetTransfer.syntax_rename,ArithmeticNormalOffsetTransfer.normal_rename,
 !ArithmeticOffsetReadbackBudget.uniform_rename.
 unfold query;rewrite !invoke_rename;reflexivity.
Qed.
Definition standard_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticStandardOffsetSetup.conditions (standards P)).
Proof. exact (and_left _ _ _ H). Defined.
Definition readback_preconditions G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetReadback.preconditions (standards P)).
Proof. eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition source_original G P (H:derives G (conditions P)) : derives G (model (src_bound P) (src_original P) (Succ (src_bound P))).
Proof. eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition source_auxiliary G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition insertion_model G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetContextSyntax.model (contexts P) (insert_table P) (Succ (context_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition context_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetContextSetup.conditions (contexts P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition context_room G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetContextConstructors.room (contexts P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition context_coding G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetContextCoding.capacities (contexts P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition target_auxiliary G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (out_aux_bound P) (out_original P) (Succ (out_bound P)) (out_aux P) (Succ (out_aux_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition typing_scope_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (Add (src_bound P) (src_bound P))) (scope_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition readback_scope_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticReadbackScopeBounds.limit (src_bound P) (src_bound P)) (scope_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition readback_input_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticNormalCarrier.limit (src_bound P)) (ArithmeticStandardOffsetSetup.src_bound (standards P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition amount_capacity G P (H:derives G (conditions P)) : derives G (Le (amount P) (ArithmeticStandardOffsetSetup.src_bound (standards P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition offset_context_capacity G P (H:derives G (conditions P)) : derives G (Le (offset_bound P) (context_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition substitution_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticOffsetSubstitutionSetup.target_bound (substitutions P)) (out_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition normal_syntax_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticNormalOffsetTransfer.syntax_bound (offset_bound P)) (out_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition normal_auxiliary_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticNormalOffsetTransfer.normal_bound (offset_bound P)) (out_aux_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition readback_syntax_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticOffsetReadbackBudget.uniform (standards P)) (out_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition readback_auxiliary_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticOffsetReadbackBudget.uniform (standards P)) (out_aux_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition original_auxiliary_capacity G P (H:derives G (conditions P)) : derives G (Le (out_bound P) (out_aux_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition typing_head_capacity G P (H:derives G (conditions P)) : derives G (Le (query Typing [context_bound P;context_bound P;context_bound P;context_bound P]) (out_aux_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition wf_head_capacity G P (H:derives G (conditions P)) : derives G (Le (query Wf [context_bound P;context_bound P]) (out_aux_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
End ArithmeticTypingOffsetSetup.
