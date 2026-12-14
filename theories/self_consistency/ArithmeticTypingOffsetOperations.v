(** Classifiers, hidden product types and substitution use actual fixed-model facts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticModelCarrier
 ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticTypingNormalCarrier ArithmeticShiftEnvelopes
 ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftConstructors ArithmeticOffsetShiftCoherenceSetup
 ArithmeticOffsetShiftProgram ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier
 ArithmeticOffsetSubstitution ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier.
Module ArithmeticTypingOffsetOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetCarrier.ArithmeticTypingOffsetCarrier.
Definition offset_original G P (H:derives G (conditions P)) :
 derives G (model (offset_bound P) (ArithmeticOffsetSubstitutionSetup.offset_syntax (substitutions P)) (Succ (offset_bound P))).
Proof. exact (ArithmeticOffsetShiftCoherenceSetup.original_model G _ (coherence_conditions G P H)). Defined.
Definition offset_model G P (H:derives G (conditions P)) :
 derives G (ArithmeticOffsetShiftProgram.model (offset_bound P)
 (ArithmeticOffsetSubstitutionSetup.offset_syntax (substitutions P)) (Succ (offset_bound P))
 (offset_table P) (Succ (offset_bound P))).
Proof. exact (ArithmeticOffsetShiftCoherenceSetup.offset_model G _ (coherence_conditions G P H)). Defined.
Definition old_offset_fact G P op xs (H:derives G (conditions P))
 (HF:derives G (fact (src_original P) (Succ (src_bound P)) op xs)) :
 derives G (fact (ArithmeticOffsetSubstitutionSetup.offset_syntax (substitutions P)) (Succ (offset_bound P)) op xs).
Proof.
 eapply ArithmeticModelCarrier.original_fact;[|exact (source_original G P H)|exact (offset_original G P H)|exact HF].
 eapply transitive;[exact (source_input_bound G P H)|
 exact (ArithmeticOffsetSubstitutionCarrier.source_to_offset G _ (substitution_conditions G P H))].
Defined.
Definition offset_syntax_fact G P op xs (H:derives G (conditions P))
 (HF:derives G (fact (ArithmeticOffsetSubstitutionSetup.offset_syntax (substitutions P)) (Succ (offset_bound P)) op xs)) :
 derives G (fact (out_original P) (Succ (out_bound P)) op xs).
Proof.
 pose proof (substitution_conditions G P H) as MS.
 eapply ArithmeticModelCarrier.original_fact;[|exact (offset_original G P H)|exact (target_original G P H)|exact HF].
 eapply transitive;[exact (ArithmeticOffsetSubstitutionCarrier.offset_to_raw G _ MS)|].
 eapply transitive;[exact (ArithmeticOffsetSubstitutionCarrier.raw_to_shift G _ MS)|].
 eapply transitive;[exact (ArithmeticOffsetSubstitutionCarrier.shift_to_target G _ MS)|exact (substitution_capacity G P H)].
Defined.
Definition classifier_offset G P k a v (H:derives G (conditions P))
 (HK:derives G (Le k (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (HA:derives G (Le (unary TSort a) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;v])) :
 derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;unary TSort a;unary TSort a]).
Proof.
 eapply (ArithmeticOffsetShiftConstructors.copy _ false);[exact (offset_model G P H)|apply reflexive|
 exact (old_offset_fact G P Natural _ H HN)|apply eq_reflexivity|].
 eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.call_bound;
 [exact HK|exact (amount_input_bound G P H)|exact HA|]|exact (ArithmeticOffsetSubstitutionSetup.offset_capacity G _ (substitution_conditions G P H))].
 apply ArithmeticShiftEnvelopes.field_envelope;eapply transitive;[exact HA|apply extend_right].
Defined.
Definition product_scope G P n D f A B a b (H:derives G (conditions P))
 (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;f;binary TPi A B]))
 (HA:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
 (HB:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b])) :
 derives G (fact (scope_table P) (Succ (scope_bound P)) Scope [n;binary TPi A B]).
Proof.
 eapply (ArithmeticScopeConstructors.node _ PiNode);[exact (scope_original G P H)|
 exact (typed_subject G P n D A (unary TSort a) H HA)|
 exact (typed_subject G P (Succ n) (binary GExtend D A) B (unary TSort b) H HB)|].
 exact (ArithmeticTypingNormalCarrier.scope_head G _ _ _ _ n D f (binary TPi A B) (typing_scope_capacity G P H) HF).
Defined.
Definition product_offset G P n D f A B a b k (H:derives G (conditions P)) (HK:derives G (Le k n))
 (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;f;binary TPi A B]))
 (HA:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
 (HB:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b])) :
 derives G (ArithmeticOffsetShiftOutputSyntax.certificate (offset_bound P) (offset_table P) (amount P) n k (binary TPi A B)).
Proof. exact (scoped_offset G P n k (binary TPi A B) H HK (product_scope G P n D f A B a b H HF HA HB)). Defined.
Definition application_substitution G P n k U B s U' B' s' (H:derives G (conditions P)) (HK:derives G (Le k n))
 (HB:derives G (fact (scope_table P) (Succ (scope_bound P)) Scope [Succ n;B]))
 (HU:derives G (fact (scope_table P) (Succ (scope_bound P)) Scope [n;U]))
 (HS:derives G (fact (scope_table P) (Succ (scope_bound P)) Scope [n;s]))
 (HO:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;U;B;s]))
 (HU':derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;U;U']))
 (HB':derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [Succ k;amount P;B;B']))
 (HS':derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;s;s'])) :
 derives G (fact (out_original P) (Succ (out_bound P)) Substitute [Zero;U';B';s']).
Proof.
 pose proof (substitution_conditions G P H) as MS.
 eapply ArithmeticModelCarrier.original_fact;[exact (substitution_capacity G P H)|
 exact (ArithmeticOffsetSubstitutionSetup.target_model G _ MS)|exact (target_original G P H)|].
 exact (ArithmeticOffsetSubstitution.substitute_transport G (substitutions P) n Zero k U B s (amount P) U' B' s'
 MS (zero G k) HK (scope_input_fact G P Scope _ H HU) (scope_input_fact G P Scope _ H HB)
 (scope_input_fact G P Scope _ H HS) (scope_input_fact G P Substitute _ H (old_scope_fact G P Substitute _ H HO))
 (amount_input_bound G P H) HU' HB' HS').
Defined.
End ArithmeticTypingOffsetOperations.
Print Assumptions ArithmeticTypingOffsetOperations.classifier_offset.
Print Assumptions ArithmeticTypingOffsetOperations.application_substitution.
