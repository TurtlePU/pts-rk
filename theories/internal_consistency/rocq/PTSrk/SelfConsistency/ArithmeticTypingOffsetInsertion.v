(** Construct an actual admissible one-declaration prefix. Its well-formedness,
    original context and lookup map are conclusions of typed normal input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticAuxiliaryTypingConstructors ArithmeticContextConstructors ArithmeticScopeSerialization
 ArithmeticContextSerialization ArithmeticCodeClosure ArithmeticSerializationBounds ArithmeticSerializationCarrier
 ArithmeticContextInsertionBounds ArithmeticContextInsertionCarrier ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetLookupSyntax ArithmeticOffsetLookupBudget
 ArithmeticOffsetContextParameters ArithmeticOffsetContextData ArithmeticOffsetContextSetup
 ArithmeticOffsetContextConstructors ArithmeticOffsetContextCoding ArithmeticOffsetPrefixLookup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier.
Module ArithmeticTypingOffsetInsertion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier.ArithmeticTypingOffsetCarrier.

Definition context_target G P (H:derives G (conditions P)) : derives G (Le (context_bound P) (out_bound P)).
Proof. eapply transitive;[apply ArithmeticSerializationCarrier.carrier_bound|
 eapply and_right;exact (context_coding G P H)]. Defined.
Definition scope_target G P (H:derives G (conditions P)) : derives G (Le (scope_bound P) (out_bound P)).
Proof. eapply transitive;[exact (scope_context_bound G P H)|exact (context_target G P H)]. Defined.
Definition raw_target G P (H:derives G (conditions P)) :
 derives G (Le (ArithmeticOffsetSubstitutionSetup.raw_source_bound (substitutions P)) (out_bound P)).
Proof. eapply transitive;[apply ArithmeticSerializationCarrier.carrier_bound|
 eapply and_left;exact (context_coding G P H)]. Defined.
Definition serialization_capacity G P (H:derives G (conditions P)) :
 derives G (Le (ArithmeticSerializationBounds.limit (scope_bound P)) (out_bound P)).
Proof. eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone;exact (scope_context_bound G P H)|
 eapply and_right;exact (context_coding G P H)]. Defined.
Definition auxiliary_fact G P op xs (H:derives G (conditions P))
 (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot op) xs)) :
 derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot op) xs).
Proof.
 eapply ArithmeticRelativeModelCarrier.two_model_fact;
 [|exact (source_target_bound G P H)|exact (source_original G P H)|exact (target_original G P H)|
  exact (source_auxiliary G P H)|exact (target_auxiliary G P H)|exact HF].
 eapply transitive;[exact (source_target_bound G P H)|exact (original_auxiliary_capacity G P H)].
Defined.
Definition scope_fact G P op xs (H:derives G (conditions P))
 (HF:derives G (fact (scope_table P) (Succ (scope_bound P)) op xs)) :
 derives G (fact (out_original P) (Succ (out_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (scope_target G P H)
 (scope_original G P H) (target_original G P H) HF). Defined.
Definition one_depth G P n (HE:derives G (Eq (amount P) (Succ Zero))) :
 derives G (Eq (Add n (amount P)) (Succ n)).
Proof.
 eapply ArithmeticEquality.transitivity;[apply addition_right;exact HE|].
 eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor;apply arithmetic,addition_zero].
Defined.

Definition envelope G P n D A U (H:derives G (conditions P))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;U])) :
 derives G (ArithmeticOffsetContextData.enclosed (contexts P) D (binary GExtend D A)).
Proof.
 apply ArithmeticContextInsertionBounds.base.
 eapply transitive;[apply reflects;exact (field_bound G _ _ (slot Typing) [n;D;A;U] 2 HT)|].
 eapply transitive;[exact (source_scope_bound G P H)|apply extend_right].
Defined.
Definition insertion_head G P n D A U (H:derives G (conditions P))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;U])) :
 derives G (Le (ArithmeticContextInsertionBounds.query n D Zero (binary GExtend D A)) (context_bound P)).
Proof. exact (ArithmeticOffsetContextConstructors.head G (contexts P) n D Zero (binary GExtend D A)
 (context_room G P H) (typed_context G P n D A U H HT) (zero G n) (envelope G P n D A U H HT)). Defined.
Definition extended_bound G P n D A U (H:derives G (conditions P))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;U])) :
 derives G (Le (binary GExtend D A) (context_bound P)).
Proof. eapply transitive;[exact (call_field G Context [n;D;Zero;binary GExtend D A] 3)|
 exact (insertion_head G P n D A U H HT)]. Defined.
Definition child_depth G P n D A U (H:derives G (conditions P))
 (HE:derives G (Eq (amount P) (Succ Zero)))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;U])) :
 derives G (Le (Succ n) (context_bound P)).
Proof.
 eapply transitive;[|eapply transitive;[apply ArithmeticContextInsertionCarrier.source_bound|exact (context_room G P H)]].
 eapply left_equality;[exact (one_depth G P n HE)|].
 apply ArithmeticAdditionOrder.monotone;
 [apply reflects;exact (field_bound G _ _ Context [n;D] 0 (typed_context G P n D A U H HT))|
  exact (amount_input_bound G P H)].
Defined.
Definition wf_head G P n D A U (H:derives G (conditions P))
 (HE:derives G (Eq (amount P) (Succ Zero)))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;U])) :
 derives G (Le (query Wf [Succ n;binary GExtend D A]) (out_aux_bound P)).
Proof.
 eapply transitive;[|exact (wf_head_capacity G P H)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact (child_depth G P n D A U H HE HT)|]].
 apply pair_monotone;[exact (extended_bound G P n D A U H HT)|apply reflexive].
Defined.
Definition codes G P n D A U (H:derives G (conditions P))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;U])) :
 derives G (And (fact (out_original P) (Succ (out_bound P)) Code [A])
 (fact (out_original P) (Succ (out_bound P)) Code [binary GExtend D A])).
Proof.
 pose proof (ArithmeticContextSerialization.context_code G _ _ _ _ n D (scope_original G P H)
 (target_original G P H) (serialization_capacity G P H) (typed_context G P n D A U H HT)) as CD.
 pose proof (ArithmeticScopeSerialization.scope_code G _ _ _ _ n A (scope_original G P H)
 (target_original G P H) (serialization_capacity G P H) (typed_subject G P n D A U H HT)) as CA.
 apply and_intro;[exact CA|].
 eapply ArithmeticCodeClosure.extension;[exact (target_original G P H)|exact CD|exact CA|].
 eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone;exact (extended_bound G P n D A U H HT)|
 eapply and_right;exact (context_coding G P H)].
Defined.

Definition lookup_map G P n D A U (H:derives G (conditions P))
 (HE:derives G (Eq (amount P) (Succ Zero)))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;U])) :
 derives G (ArithmeticOffsetContextData.mapped (contexts P) D (binary GExtend D A) Zero).
Proof.
 pose proof (eq_subst G (Succ Zero) (amount P)
  (ArithmeticOffsetLookupSyntax.mapped
   (ArithmeticOffsetSubstitutionSetup.rename_parameters S (substitutions P))
   (shift_term (scope_bound P)) (shift_term (scope_table P)) (shift_term (out_bound P))
   (shift_term (out_original P)) (shift_term D) (shift_term (binary GExtend D A)) Zero (Var 0))) as EQ.
 unfold inst in EQ;rewrite !ArithmeticOffsetLookupSyntax.mapped_subst,
 !ArithmeticOffsetSubstitutionSetup.parameters_inst in EQ;cbn [subst_term replace_zero] in EQ;rewrite !instantiate_shift_term in EQ.
 apply (EQ (symmetry _ _ _ HE)).
 eapply ArithmeticOffsetPrefixLookup.extension;
 [exact (lookup_ready G P H)|exact (raw_target G P H)| |exact (typed_context G P n D A U H HT)| | |].
 - eapply left_equality;[exact HE|exact (amount_input_bound G P H)].
 - exact (ArithmeticOffsetPrefixLookup.identity G _ _ _ _ _ D (lookup_ready G P H) (scope_target G P H)).
 - eapply and_left;exact (codes G P n D A U H HT).
 - eapply transitive;[apply ArithmeticOffsetLookupBudget.dominates|exact (ArithmeticOffsetContextSetup.head_capacity G (contexts P) (context_conditions G P H))].
   + eapply transitive;[apply reflects;exact (field_bound G _ _ (slot Typing) [n;D;A;U] 1 HT)|exact (source_context_bound G P H)].
   + eapply transitive;[apply reflects;exact (field_bound G _ _ (slot Typing) [n;D;A;U] 2 HT)|exact (source_context_bound G P H)].
Defined.

Definition scope_extension G P n D A U (H:derives G (conditions P))
 (HE:derives G (Eq (amount P) (Succ Zero)))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;U])) :
 derives G (fact (out_original P) (Succ (out_bound P)) Context [Succ n;binary GExtend D A]).
Proof.
 eapply ArithmeticContextConstructors.extension;
 [exact (target_original G P H)|exact (scope_fact G P Context _ H (typed_context G P n D A U H HT))|
  exact (scope_fact G P Scope _ H (typed_subject G P n D A U H HT))|].
 eapply transitive;[|exact (context_target G P H)].
 eapply transitive;[eapply ArithmeticContextInsertionCarrier.context_head|exact (context_room G P H)].
 - eapply left_equality;[exact (one_depth G P n HE)|].
   apply ArithmeticAdditionOrder.monotone;
   [apply reflects;exact (field_bound G _ _ Context [n;D] 0 (typed_context G P n D A U H HT))|
    exact (amount_input_bound G P H)].
 - eapply transitive;[apply reflects;exact (field_bound G _ _ Context [n;D] 1 (typed_context G P n D A U H HT))|apply extend_right].
 - exact (envelope G P n D A U H HT).
Defined.

Definition wellformed_extension G P n D A a v (H:derives G (conditions P))
 (HE:derives G (Eq (amount P) (Succ Zero)))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
 (HN:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Normal) [n;A]))
 (HV:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;v])) :
 derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Succ n;binary GExtend D A]).
Proof. exact (ArithmeticAuxiliaryTypingConstructors.wf_extension G _ _ _ _ n D A a v
 (target_auxiliary G P H) (original_auxiliary_capacity G P H)
 (auxiliary_fact G P Typing _ H HT) (auxiliary_fact G P Normal _ H HN)
 (old_fact G P Natural _ H HV) (wf_head G P n D A (unary TSort a) H HE HT)). Defined.

Definition construct G P n D A a v (H:derives G (conditions P))
 (HE:derives G (Eq (amount P) (Succ Zero)))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
 (HN:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Normal) [n;A]))
 (HV:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;v])) :
 derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P))
 n D Zero (binary GExtend D A)).
Proof.
 pose proof (wellformed_extension G P n D A a v H HE HT HN HV) as HW.
 eapply (ArithmeticOffsetContextConstructors.base G (contexts P));
 [exact (insertion_model G P H)|exact (context_room G P H)|exact (typed_context G P n D A (unary TSort a) H HT)|
  |exact (lookup_map G P n D A (unary TSort a) H HE HT)|
  eapply and_right;exact (codes G P n D A (unary TSort a) H HT)|exact (envelope G P n D A (unary TSort a) H HT)].
 eapply ArithmeticFactTransport.transport;[|exact HW].
 split;[apply symmetry;exact (one_depth G P n HE)|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticTypingOffsetInsertion.
Print Assumptions ArithmeticTypingOffsetInsertion.lookup_map.
Print Assumptions ArithmeticTypingOffsetInsertion.scope_extension.
Print Assumptions ArithmeticTypingOffsetInsertion.construct.
