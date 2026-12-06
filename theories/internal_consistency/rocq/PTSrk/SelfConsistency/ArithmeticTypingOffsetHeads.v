(** All typing and context query bounds use the same fixed target carriers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder
 ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOffsetContextData ArithmeticOffsetContextConstructors
 ArithmeticContextInsertionCarrier ArithmeticOffsetSubstitutionSetup ArithmeticNormalOffsetTransfer
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier.
Module ArithmeticTypingOffsetHeads.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetCarrier.ArithmeticTypingOffsetCarrier.
Definition length_bound G P n D (H:derives G (conditions P))
 (HD:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [n;D])) :
 derives G (Le (Add n (amount P)) (context_bound P)).
Proof.
 eapply (ArithmeticOrderDeductions.transitive G (Add n (amount P))
 (ArithmeticOffsetContextData.seed (contexts P)) (context_bound P)).
 - apply ArithmeticAdditionOrder.monotone;
   [apply reflects;exact (field_bound G _ _ Context [n;D] 0 HD)|exact (amount_input_bound G P H)].
 - eapply transitive;[apply ArithmeticContextInsertionCarrier.source_bound|exact (context_room G P H)].
Defined.
Definition offset_field G P k t u j (H:derives G (conditions P))
 (HF:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;t;u])) :
 derives G (Le (nth j [k;amount P;t;u] Zero) (context_bound P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G _ _ Shift [k;amount P;t;u] j HF)|
 exact (offset_context_capacity G P H)]. Defined.
Definition wf_head G P n D k E (H:derives G (conditions P))
 (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
 (HD:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [n;D])) :
 derives G (Le (query Wf [Add n (amount P);E]) (out_aux_bound P)).
Proof.
 eapply transitive;[|exact (wf_head_capacity G P H)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact (length_bound G P n D H HD)|]].
 apply pair_monotone;[apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 3 HI)|apply reflexive].
Defined.
Definition typing_head G P n D k E t A u B (H:derives G (conditions P))
 (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
 (HD:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [n;D]))
 (HS:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;t;u]))
 (HT:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;A;B])) :
 derives G (Le (query Typing [Add n (amount P);E;u;B]) (out_aux_bound P)).
Proof.
 eapply transitive;[|exact (typing_head_capacity G P H)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact (length_bound G P n D H HD)|]].
 apply pair_monotone;[apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 3 HI)|].
 apply pair_monotone;[exact (offset_field G P k t u 3 H HS)|].
 apply pair_monotone;[exact (offset_field G P k A B 3 H HT)|apply reflexive].
Defined.
Definition normal_preserved G P n k t u (H:derives G (conditions P)) (HK:derives G (Le k n))
 (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Normal) [n;t]))
 (HS:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;t;u])) :
 derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Normal) [Add n (amount P);u]).
Proof.
 pose proof (substitution_conditions G P H) as MS.
 exact (ArithmeticNormalOffsetTransfer.construct G true
 (ArithmeticOffsetSubstitutionSetup.coherence (substitutions P))
 (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))
 (ArithmeticOffsetSubstitutionSetup.source_table (substitutions P))
 (src_bound P) (src_original P) (src_bound P) (src_aux P)
 (out_bound P) (out_original P) (out_aux_bound P) (out_aux P) n k (amount P) t u
 (coherence_conditions G P H) (input_original G P H) (source_original G P H)
 (source_input_bound G P H) (source_auxiliary G P H) (target_original G P H) (target_auxiliary G P H)
 (ArithmeticOffsetSubstitutionSetup.offset_capacity G _ MS)
 (ArithmeticOffsetSubstitutionSetup.offset_scope_capacity G _ MS)
 (normal_syntax_capacity G P H) (normal_auxiliary_capacity G P H) HK
 (scope_input_fact G P Scope [n;t] H (normal_subject G P n t H HF)) HF (amount_input_bound G P H) HS).
Defined.
End ArithmeticTypingOffsetHeads.
Print Assumptions ArithmeticTypingOffsetHeads.typing_head.
Print Assumptions ArithmeticTypingOffsetHeads.normal_preserved.
