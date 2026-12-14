(** A bounded prefix invariant built from actual typed normal declarations.
    It records original Context and Code, Wf and the derived lookup map.
    No new finite relation or target-success axiom is introduced. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticModelCarrier ArithmeticContextConstructors
 ArithmeticAuxiliaryTypingConstructors ArithmeticScopeSerialization ArithmeticContextSerialization
 ArithmeticCodeClosure ArithmeticSerializationBounds ArithmeticShiftEnvelopes ArithmeticPairEnvelope
 ArithmeticContextInsertionBounds ArithmeticContextInsertionCarrier ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetLookupSyntax ArithmeticOffsetLookupBudget ArithmeticOffsetContextData ArithmeticOffsetContextSetup
 ArithmeticOffsetContextConstructors ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetInsertion ArithmeticOffsetPrefixLookup.
Module ArithmeticTypedOffsetPrefix.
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
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier.ArithmeticTypingOffsetCarrier
 ArithmeticTypingOffsetInsertion.ArithmeticTypingOffsetInsertion.

Definition mapped P D E d:=ArithmeticOffsetLookupSyntax.mapped (substitutions P)
 (scope_bound P) (scope_table P) (out_bound P) (out_original P) D E Zero d.
Definition state P n D d E:=And
 (fact (out_original P) (Succ (out_bound P)) Context [Add n d;E]) (And
 (fact (out_original P) (Succ (out_bound P)) Code [E]) (And
 (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Add n d;E]) (mapped P D E d))).
Lemma state_bounded P n D d E : bounded (state P n D d E).
Proof. unfold state;apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|]].
 apply bounded_and;[apply fact_bounded|apply ArithmeticOffsetLookupSyntax.mapped_bounded]. Qed.
Lemma state_rename P n D d E f : rename_formula f (state P n D d E)=
 state (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f d) (rename_term f E).
Proof. unfold state,mapped;cbn [rename_formula];rewrite !fact_rename,ArithmeticOffsetLookupSyntax.mapped_rename;reflexivity. Qed.
Lemma state_subst P n D d E f : subst_formula f (state P n D d E)=
 state (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f d) (subst_term f E).
Proof. unfold state,mapped;cbn [subst_formula];rewrite !fact_subst,ArithmeticOffsetLookupSyntax.mapped_subst;reflexivity. Qed.

Definition initial G P n D (H:derives G (conditions P))
 (HW:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Wf) [n;D])) :
 derives G (state P n D Zero D).
Proof.
 pose proof (wf_scope G P n D H HW) as SD.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (scope_fact G P Context _ H SD)].
   split;[apply symmetry;apply arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]].
 - apply and_intro.
   + exact (ArithmeticContextSerialization.context_code G _ _ _ _ n D (scope_original G P H)
     (target_original G P H) (serialization_capacity G P H) SD).
   + apply and_intro.
     * eapply ArithmeticFactTransport.transport;[|exact (auxiliary_fact G P Wf _ H HW)].
       split;[apply symmetry;apply arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]].
     * exact (ArithmeticOffsetPrefixLookup.identity G _ _ _ _ _ D (lookup_ready G P H) (scope_target G P H)).
Defined.

Definition prefix_envelope G P D E
 (BE:derives G (Le E (ArithmeticOffsetContextData.seed (contexts P)))) :
 derives G (ArithmeticOffsetContextData.enclosed (contexts P) D E).
Proof.
 apply ArithmeticShiftEnvelopes.input_envelope.
 eapply transitive;[exact BE|].
 eapply transitive;[apply successor_right,reflexive|apply extend_right].
Defined.
Definition seed_context G P (H:derives G (conditions P)) :
 derives G (Le (ArithmeticOffsetContextData.seed (contexts P)) (context_bound P)).
Proof. eapply transitive;[apply ArithmeticContextInsertionCarrier.source_bound|exact (context_room G P H)]. Defined.
Definition depth G P n D d (H:derives G (conditions P))
 (SC:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [n;D]))
 (HD:derives G (Le d (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P)))) :
 derives G (Le (Add n d) (ArithmeticOffsetContextData.seed (contexts P))).
Proof. apply ArithmeticAdditionOrder.monotone;
 [apply reflects;exact (field_bound G _ _ Context [n;D] 0 SC)|exact HD]. Defined.
Definition original_head G P n D d E (H:derives G (conditions P))
 (SC:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [n;D]))
 (HD:derives G (Le d (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (BE:derives G (Le E (ArithmeticOffsetContextData.seed (contexts P)))) :
 derives G (Le (invoke Context [Add n d;E]) (out_bound P)).
Proof.
 eapply transitive;[|exact (context_target G P H)].
 eapply transitive;[eapply ArithmeticContextInsertionCarrier.context_head|exact (context_room G P H)].
 - exact (depth G P n D d H SC HD).
 - eapply transitive;[apply reflects;exact (field_bound G _ _ Context [n;D] 1 SC)|apply extend_right].
 - exact (prefix_envelope G P D E BE).
Defined.
Definition wellformed_head G P n D d E (H:derives G (conditions P))
 (SC:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [n;D]))
 (HD:derives G (Le d (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (BE:derives G (Le E (ArithmeticOffsetContextData.seed (contexts P)))) :
 derives G (Le (query Wf [Add n d;E]) (out_aux_bound P)).
Proof.
 eapply transitive;[|exact (wf_head_capacity G P H)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply pair_monotone;[|apply reflexive]]];
 eapply transitive;[exact (depth G P n D d H SC HD)|exact (seed_context G P H)|exact BE|exact (seed_context G P H)].
Defined.

Definition extension G P n D d E A a v M R
 (H:derives G (conditions P))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (SC:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [n;D]))
 (SP:derives G (state P n D d E))
 (MR:derives G (model M R (Succ M))) (MC:derives G (Le M (context_bound P)))
 (SA:derives G (fact R (Succ M) Scope [Add n d;A]))
 (TA:derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [Add n d;E;A;unary TSort a]))
 (NA:derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Normal) [Add n d;A]))
 (NV:derives G (fact (out_original P) (Succ (out_bound P)) Natural [a;v]))
 (BE:derives G (Le (binary GExtend E A) (ArithmeticOffsetContextData.seed (contexts P)))) :
 derives G (state P n D (Succ d) (binary GExtend E A)).
Proof.
 assert (CM:derives G (Le M (out_bound P))) by (eapply transitive;[exact MC|exact (context_target G P H)]).
 assert (CE:derives G (Le (binary GExtend E A) (context_bound P)))
 by (eapply transitive;[exact BE|exact (seed_context G P H)]).
 assert (CA:derives G (fact (out_original P) (Succ (out_bound P)) Code [A])).
 { eapply ArithmeticScopeSerialization.scope_code;[exact MR|exact (target_original G P H)| |exact SA].
   eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone;exact MC|
    eapply and_right;exact (context_coding G P H)]. }
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|eapply ArithmeticContextConstructors.extension;
   [exact (target_original G P H)|eapply and_left;exact SP|
    exact (ArithmeticModelCarrier.original_fact G M (out_bound P) R (out_original P) Scope _ CM MR (target_original G P H) SA)|]].
   + split;[apply symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]].
   + eapply left_equality;[|exact (original_head G P n D (Succ d) (binary GExtend E A) H SC HD BE)].
     apply ArithmeticFactTransport.call_equal.
     split;[apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]].
 - apply and_intro.
   + eapply ArithmeticCodeClosure.extension;[exact (target_original G P H)|eapply and_left;eapply and_right;exact SP|exact CA|].
     eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone;exact CE|
      eapply and_right;exact (context_coding G P H)].
   + apply and_intro.
     * eapply ArithmeticFactTransport.transport;[|eapply ArithmeticAuxiliaryTypingConstructors.wf_extension;
       [exact (target_auxiliary G P H)|exact (original_auxiliary_capacity G P H)|exact TA|exact NA|exact NV|]].
       -- split;[apply symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]].
       -- eapply left_equality;[|exact (wellformed_head G P n D (Succ d) (binary GExtend E A) H SC HD BE)].
          apply ArithmeticFactTransport.call_equal.
          split;[apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]].
     * eapply ArithmeticOffsetPrefixLookup.extension;
       [exact (lookup_ready G P H)|exact (raw_target G P H)|exact HD|exact SC|
        eapply and_right;eapply and_right;eapply and_right;exact SP|exact CA|].
       eapply transitive;[apply ArithmeticOffsetLookupBudget.dominates|
        exact (ArithmeticOffsetContextSetup.head_capacity G (contexts P) (context_conditions G P H))].
       -- eapply transitive;[apply forget_successor,first_bound|exact CE].
       -- eapply transitive;[apply forget_successor,second_bound|exact CE].
Defined.

Definition realize G P n D E (H:derives G (conditions P))
 (SC:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [n;D]))
 (SP:derives G (state P n D (amount P) E))
 (BE:derives G (Le E (ArithmeticOffsetContextData.seed (contexts P)))) :
 derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D Zero E).
Proof.
 eapply (ArithmeticOffsetContextConstructors.base G (contexts P));
 [exact (insertion_model G P H)|exact (context_room G P H)|exact SC|
  eapply and_left;eapply and_right;eapply and_right;exact SP|
  eapply and_right;eapply and_right;eapply and_right;exact SP|
  eapply and_left;eapply and_right;exact SP|exact (prefix_envelope G P D E BE)].
Defined.
End ArithmeticTypedOffsetPrefix.
Print Assumptions ArithmeticTypedOffsetPrefix.initial.
Print Assumptions ArithmeticTypedOffsetPrefix.extension.
Print Assumptions ArithmeticTypedOffsetPrefix.realize.
