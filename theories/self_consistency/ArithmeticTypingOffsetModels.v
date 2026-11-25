(** The existing fixed setup supplies every original model and inclusion. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticModelCarrier
 ArithmeticScopeCarrier ArithmeticTypingScopes ArithmeticOffsetLookupOperations ArithmeticOffsetContextSetup
 ArithmeticOffsetContextBounds ArithmeticOffsetContextConstructors ArithmeticOffsetContextCoding
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftCoherenceSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.
Module ArithmeticTypingOffsetModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup.
Definition lookup_ready G P (H:derives G (conditions P)) :
 derives G (ArithmeticOffsetLookupOperations.ready (substitutions P)
 (scope_bound P) (scope_table P) (out_bound P) (out_original P)).
Proof. exact (ArithmeticOffsetContextSetup.lookup_ready G (contexts P) (context_conditions G P H)). Defined.
Definition substitution_conditions G P (H:derives G (conditions P)) :
 derives G (ArithmeticOffsetSubstitutionSetup.conditions (substitutions P)).
Proof. exact (ArithmeticOffsetContextBounds.substitutions_ready G (contexts P) (context_conditions G P H)). Defined.
Definition coherence_conditions G P (H:derives G (conditions P)) :
 derives G (ArithmeticOffsetShiftCoherenceSetup.conditions (ArithmeticOffsetSubstitutionSetup.coherence (substitutions P))).
Proof. exact (ArithmeticOffsetSubstitutionSetup.coherence_conditions G (substitutions P) (substitution_conditions G P H)). Defined.
Definition scope_original G P (H:derives G (conditions P)) :
 derives G (model (scope_bound P) (scope_table P) (Succ (scope_bound P))).
Proof. exact (ArithmeticOffsetLookupOperations.source_model G _ _ _ _ _ (lookup_ready G P H)). Defined.
Definition target_original G P (H:derives G (conditions P)) :
 derives G (model (out_bound P) (out_original P) (Succ (out_bound P))).
Proof. exact (ArithmeticOffsetContextCoding.target G (contexts P) (context_conditions G P H)). Defined.
Definition input_original G P (H:derives G (conditions P)) :
 derives G (model (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))
 (ArithmeticOffsetSubstitutionSetup.source_table (substitutions P))
 (Succ (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P)))).
Proof. exact (ArithmeticOffsetSubstitutionSetup.source_model G (substitutions P) (substitution_conditions G P H)). Defined.
Definition source_scope_bound G P (H:derives G (conditions P)) :
 derives G (Le (src_bound P) (scope_bound P)).
Proof. exact (ArithmeticTypingScopes.source_bound G _ _ _ (typing_scope_capacity G P H)). Defined.
Definition declaration_capacity G P (H:derives G (conditions P)) :
 derives G (Le (ArithmeticScopeCarrier.scope_limit (src_bound P)) (scope_bound P)).
Proof. exact (ArithmeticTypingScopes.declaration_capacity G _ _ _ (typing_scope_capacity G P H)). Defined.
Definition scope_input_capacity G P (H:derives G (conditions P)) :
 derives G (Le (ArithmeticScopeCarrier.scope_limit (scope_bound P))
 (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))).
Proof. exact (ArithmeticOffsetLookupOperations.scope_capacity G _ _ _ _ _ (lookup_ready G P H)). Defined.
Definition scope_input_bound G P (H:derives G (conditions P)) :
 derives G (Le (scope_bound P) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))).
Proof. exact (ArithmeticScopeCarrier.carrier_bound G _ _ (scope_input_capacity G P H)). Defined.
Definition source_input_bound G P (H:derives G (conditions P)) :
 derives G (Le (src_bound P) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))).
Proof. eapply transitive;[exact (source_scope_bound G P H)|exact (scope_input_bound G P H)]. Defined.
Definition amount_input_bound G P (H:derives G (conditions P)) :
 derives G (Le (amount P) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))).
Proof. exact (ArithmeticOffsetContextSetup.amount_bound G (contexts P) (context_conditions G P H)). Defined.
Definition scope_context_bound G P (H:derives G (conditions P)) : derives G (Le (scope_bound P) (context_bound P)).
Proof. exact (ArithmeticOffsetContextConstructors.source_context_bound G (contexts P) (context_room G P H)). Defined.
Definition source_context_bound G P (H:derives G (conditions P)) : derives G (Le (src_bound P) (context_bound P)).
Proof. eapply transitive;[exact (source_scope_bound G P H)|exact (scope_context_bound G P H)]. Defined.
Definition source_target_bound G P (H:derives G (conditions P)) : derives G (Le (src_bound P) (out_bound P)).
Proof. eapply transitive;[exact (source_input_bound G P H)|].
 eapply transitive;[exact (ArithmeticOffsetSubstitutionCarrier.source_to_target G (substitutions P) (substitution_conditions G P H))|
 exact (substitution_capacity G P H)]. Defined.
Definition scope_input_fact G P op xs (H:derives G (conditions P))
 (HF:derives G (fact (scope_table P) (Succ (scope_bound P)) op xs)) :
 derives G (fact (ArithmeticOffsetSubstitutionSetup.source_table (substitutions P))
 (Succ (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))) op xs).
Proof. exact (ArithmeticOffsetLookupOperations.source_fact G _ _ _ _ _ op xs (lookup_ready G P H) HF). Defined.
Definition old_scope_fact G P op xs (H:derives G (conditions P))
 (HF:derives G (fact (src_original P) (Succ (src_bound P)) op xs)) :
 derives G (fact (scope_table P) (Succ (scope_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_scope_bound G P H)
 (source_original G P H) (scope_original G P H) HF). Defined.
Definition old_fact G P op xs (H:derives G (conditions P))
 (HF:derives G (fact (src_original P) (Succ (src_bound P)) op xs)) :
 derives G (fact (out_original P) (Succ (out_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_target_bound G P H)
 (source_original G P H) (target_original G P H) HF). Defined.
End ArithmeticTypingOffsetModels.
Print Assumptions ArithmeticTypingOffsetModels.source_input_bound.
Print Assumptions ArithmeticTypingOffsetModels.old_fact.
