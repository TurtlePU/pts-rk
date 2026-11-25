(** Construct the next captured-row prefix from the actual well-formed
    context and computed typed normal declaration. Lookup heads are paid
    by the existing context capacity, rather than a new guard. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticStructuralCallBounds ArithmeticFactTransport ArithmeticScopeSerialization ArithmeticSerializationBounds
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetReamount ArithmeticTypedOffsetPrefix ArithmeticTypedOffsetPrefixRebase
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetContextData ArithmeticOffsetContextSetup
 ArithmeticOffsetLookupBudget ArithmeticScopePolynomialRecovery ArithmeticFusedFutureTyping ArithmeticFusedFutureAnchor ArithmeticFusedClosurePrefixShift.
Module ArithmeticFusedClosurePrefixFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation sub:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation ctx:=ArithmeticTypingOffsetParameters.contexts.
Local Abbreviation out:=ArithmeticTypingOffsetParameters.out_bound.
Local Abbreviation ot:=ArithmeticTypingOffsetParameters.out_original.
Local Abbreviation aux:=ArithmeticTypingOffsetParameters.out_aux.
Local Abbreviation ab:=ArithmeticTypingOffsetParameters.out_aux_bound.
Definition lookup_head G Q b n D A (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (SC:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) ArithmeticCheckerProgram.Context [n;D]))
 (BB:derives G (Le b (ArithmeticTypingOffsetParameters.src_bound Q)))
 (BE:derives G (Le (ext D A) (ArithmeticOffsetContextData.seed (ctx Q)))):
 derives G (Le (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Lookup [ext D A;n;b]) (out Q)).
Proof.
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions G Q MQ) as MS.
 pose proof (transitive G _ _ _ BE (ArithmeticTypedOffsetPrefix.seed_context G Q MQ)) as BC.
 assert (BD:derives G (Le D (ArithmeticTypingOffsetParameters.context_bound Q))) by
 (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact BC]).
 assert (BA:derives G (Le A (ArithmeticTypingOffsetParameters.context_bound Q))) by
 (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact BC]).
 assert (BN:derives G (Le n (Add (ArithmeticTypingOffsetParameters.scope_bound Q) (ArithmeticOffsetSubstitutionSetup.source_bound (sub Q))))).
 { eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [n;D] 0 SC)|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (BV:derives G (Le b (ArithmeticOffsetSubstitutionSetup.offset_bound (sub Q)))).
 { eapply transitive;[exact BB|eapply transitive;[exact (ArithmeticTypingOffsetModels.source_input_bound G Q MQ)|exact (ArithmeticOffsetSubstitutionCarrier.source_to_offset G (sub Q) MS)]]. }
 eapply transitive;[|exact (ArithmeticOffsetContextSetup.head_capacity G (ctx Q) (ArithmeticTypingOffsetSetup.context_conditions G Q MQ))].
 unfold ArithmeticOffsetContextSetup.capacity,ArithmeticOffsetLookupBudget.uniform,ArithmeticCheckerProgram.invoke,
 ArithmeticCheckerProgram.binary,ArithmeticCheckerProgram.unary.
 repeat first [exact BN|exact BV|exact BD|exact BA|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
Definition construct G Q J b n D A g gv h c s I M R
 (IN:derives G (ArithmeticFusedFutureTyping.interpretation Q J))
 (SC:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) ArithmeticCheckerProgram.Context [n;D]))
 (WF:derives G (ArithmeticCheckerFacts.fact (aux Q) (Succ (ab Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]))
 (MR:derives G (ArithmeticCheckerFacts.model M R (Succ M)))
 (MC:derives G (Le M (ArithmeticTypingOffsetParameters.context_bound Q)))
 (SA:derives G (ArithmeticCheckerFacts.fact R (Succ M) ArithmeticCheckerProgram.Scope [n;A]))
 (TA:derives G (ArithmeticCheckerFacts.fact (aux Q) (Succ (ab Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
 [n;D;A;ArithmeticCheckerProgram.unary TSort g]))
 (NA:derives G (ArithmeticCheckerFacts.fact (aux Q) (Succ (ab Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]))
 (NV:derives G (ArithmeticCheckerFacts.fact (ot Q) (Succ (out Q)) ArithmeticCheckerProgram.Natural [g;gv]))
 (BE:derives G (Le (ext D A) (ArithmeticOffsetContextData.seed (ctx Q))))
 (HR:derives G (Le (Add one h) (ArithmeticTypingOffsetParameters.amount Q)))
 (HC:derives G (Le (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Context [Add n one;ext D A]) c))
 (FC:derives G (Le (ArithmeticFusedFutureAnchor.floor c) (ArithmeticTypingOffsetParameters.scope_bound Q)))
 (FS:derives G (Le (ArithmeticScopePolynomialRecovery.capacity s) (ArithmeticOffsetSubstitutionSetup.source_bound (sub Q))))
 (HS:derives G (Le (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Scope [Add n one;b]) s))
 (BB:derives G (Le b (ArithmeticTypingOffsetParameters.src_bound Q))) (BN:derives G (Le (Succ n) b))
 (NEXT:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount Q h I))):
 derives G (ArithmeticFusedClosurePrefixShift.frame Q J b n D A h c s I).
Proof.
 pose proof (and_left _ _ _ IN) as MQ.
 pose proof (ArithmeticTypedOffsetPrefixRebase.initial G Q n D MQ SC WF) as SP.
 assert (HD:derives G (Le one (ArithmeticOffsetSubstitutionSetup.source_bound (sub Q)))).
 { eapply transitive;[|exact (ArithmeticTypingOffsetModels.amount_input_bound G Q MQ)].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact HR]. }
 assert (S0:derives G (ArithmeticCheckerFacts.fact R (Succ M) ArithmeticCheckerProgram.Scope [Add n Zero;A])).
 { eapply ArithmeticFactTransport.transport;[|exact SA];split;[apply symmetry,arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]]. }
 assert (T0:derives G (ArithmeticCheckerFacts.fact (aux Q) (Succ (ab Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
 [Add n Zero;D;A;ArithmeticCheckerProgram.unary TSort g])).
 { eapply ArithmeticFactTransport.transport;[|exact TA];split;[apply symmetry,arithmetic,addition_zero|do 3 (split;[apply eq_reflexivity|]);exact tt]. }
 assert (N0:derives G (ArithmeticCheckerFacts.fact (aux Q) (Succ (ab Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Add n Zero;A])).
 { eapply ArithmeticFactTransport.transport;[|exact NA];split;[apply symmetry,arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]]. }
 pose proof (ArithmeticTypedOffsetPrefix.extension G Q n D Zero D A g gv M R MQ HD SC SP MR MC S0 T0 N0 NV BE) as EXT.
 assert (CA:derives G (ArithmeticCheckerFacts.fact (ot Q) (Succ (out Q)) ArithmeticCheckerProgram.Code [A])).
 { eapply ArithmeticScopeSerialization.scope_code;[exact MR|exact (ArithmeticTypingOffsetModels.target_original G Q MQ)| |exact SA].
   eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone;exact MC|eapply and_right;exact (ArithmeticTypingOffsetSetup.context_coding G Q MQ)]. }
 unfold ArithmeticFusedClosurePrefixShift.frame;apply and_intro;[|apply and_intro;[exact IN|apply and_intro;[exact FS|apply and_intro;
 [exact HS|apply and_intro;[exact (lookup_head G Q b n D A MQ SC BB BE)|apply and_intro;
 [exact CA|apply and_intro;[exact BB|apply and_intro;[exact BN|exact NEXT]]]]]]]].
 unfold ArithmeticFusedFutureAnchor.start;do 5 (apply and_intro;[assumption|]);exact FC.
Defined.
End ArithmeticFusedClosurePrefixFrame.
Print Assumptions ArithmeticFusedClosurePrefixFrame.lookup_head.
Print Assumptions ArithmeticFusedClosurePrefixFrame.construct.
