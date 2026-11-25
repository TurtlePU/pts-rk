(** An offset identity image has literal variable support in the retained
    context. Its classifier is transported by the existing prefix lookup map;
    no typing or normality observation in a larger source carrier is needed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticModelCarrier
 ArithmeticBinaryConstructors ArithmeticNaturalFunctionality ArithmeticIndexOffset ArithmeticOffsetShiftProgram ArithmeticOffsetShiftIndexView
 ArithmeticOffsetVariableProvenance ArithmeticSourceModelWitnesses ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetOrigin
 ArithmeticOffsetLookupSyntax ArithmeticTypedOffsetPrefix ArithmeticPrefixVariableSyntax ArithmeticPrefixTypingSupport.
Module ArithmeticOffsetIdentitySupport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup.
Local Abbreviation Q:=substitutions.
Local Abbreviation R P:=(ArithmeticOffsetSubstitutionSetup.offset_syntax (Q P)).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation numeral_fact P a i:=(fact (R P) (Succ (offset_bound P)) Natural [a;i]).
Local Abbreviation look P D i A:=(fact (scope_table P) (Succ (scope_bound P)) Lookup [D;i;A]).
Local Abbreviation entry P L n E u V:=(ArithmeticPrefixVariableSyntax.entry (out_bound P) (out_original P) L n E u V).
Definition offset_output G P (M:derives G (conditions P)):derives G (Le (offset_bound P) (out_bound P)).
Proof. eapply transitive;[exact (offset_context_capacity _ _ M)|exact (ArithmeticTypingOffsetInsertion.context_target _ _ M)]. Defined.
Definition numeral G P L n D d E i A u V c (M:derives G (conditions P))
 (DD:derives G (Le d (ArithmeticOffsetSubstitutionSetup.source_bound (Q P))))
 (BI:derives G (Le (Succ i) n)) (LK:derives G (look P D i A))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state P n D d E)) (OV:derives G (off P Zero d A V))
 (EQ:derives G (Eq u (unary TVar c))) (NU:derives G (numeral_fact P c (Add i d)))
 (BU:derives G (Le u L)) (BN:derives G (Le (Add n d) L)):derives G (entry P L (Add n d) E u V).
Proof.
 eapply (ArithmeticPrefixVariableSyntax.introduce _ _ _ _ _ _ _ _ c (Add i d));[exact BU|exact BN|].
 apply and_intro;[exact EQ|apply and_intro].
 - eapply ArithmeticModelCarrier.original_fact;[exact (offset_output _ _ M)|
   exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (ArithmeticTypingOffsetModels.coherence_conditions _ _ M))|
   exact (ArithmeticTypingOffsetModels.target_original _ _ M)|exact NU].
 - apply and_intro.
   + eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticAdditionOrder.left_monotone;exact BI].
   + eapply (ArithmeticOffsetLookupSyntax.use_map _ (Q P) (scope_bound P) (scope_table P) (out_bound P) (out_original P) D E Zero d i A (Add i d) V).
     * do 3 eapply and_right;exact PF.
     * exact DD.
     * exact LK.
     * apply or_right,and_intro;[apply zero|apply eq_reflexivity].
     * exact OV.
Defined.
Definition shifted G P L n D d E a i A u V (M:derives G (conditions P))
 (DD:derives G (Le d (ArithmeticOffsetSubstitutionSetup.source_bound (Q P))))
 (NI:derives G (numeral_fact P a i)) (BI:derives G (Le (Succ i) n)) (LK:derives G (look P D i A))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state P n D d E))
 (OU:derives G (off P Zero d (unary TVar a) u)) (OV:derives G (off P Zero d A V))
 (BU:derives G (Le u L)) (BN:derives G (Le (Add n d) L)):derives G (entry P L (Add n d) E u V).
Proof.
 eapply (ArithmeticOffsetVariableProvenance.observe G (offset_bound P) (R P) (offset_table P) Zero d a u);
 [exact (ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ (ArithmeticTypingOffsetModels.coherence_conditions _ _ M))|exact OU|].
 intros K f above j c mv NJ CUT EQ NC.
 destruct above.
 - pose proof (mv _ M) as MM;rewrite conditions_rename in MM.
   pose proof (mv _ NI) as NN;rewrite fact_rename in NN.
   pose proof (mv _ LK) as LL;rewrite fact_rename in LL.
   pose proof (mv _ PF) as PP;rewrite ArithmeticTypedOffsetPrefix.state_rename in PP.
   pose proof (mv _ OV) as VV;rewrite ArithmeticTypingOffsetOrigin.offset_rename in VV.
   pose proof (mv _ DD) as DB;cbn [rename_formula] in DB.
   pose proof (mv _ BI) as IB;cbn [rename_formula rename_term] in IB.
   pose proof (mv _ BU) as UB;cbn [rename_formula] in UB.
   pose proof (mv _ BN) as NB;cbn [rename_formula rename_term] in NB.
   pose (P':=rename_parameters f P).
   assert (EJ:derives K (Eq j (rename_term f i))).
   { eapply ArithmeticNaturalFunctionality.natural_unique;
     [exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (ArithmeticTypingOffsetModels.coherence_conditions _ P' MM))|exact NJ|exact NN]. }
   rewrite ArithmeticPrefixVariableSyntax.entry_rename;cbn [rename_term].
   eapply (numeral _ P' (rename_term f L) (rename_term f n) (rename_term f D) (rename_term f d) (rename_term f E)
     (rename_term f i) (rename_term f A) (rename_term f u) (rename_term f V) c);
   [exact MM|exact DB|exact IB|exact LL|exact PP|exact VV|exact EQ| |exact UB|exact NB].
   eapply ArithmeticFactTransport.transport;[|exact NC];split;[apply eq_reflexivity|split;[apply addition;[exact EJ|apply eq_reflexivity]|exact tt]].
 - apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply transitive;[exact CUT|apply zero].
Defined.
(** Variable support is independent of the chosen origin fields. In
    particular it can seed a zero family rebased at this current context. *)
Definition rebase G P L n D d E a i A u V m C h (M:derives G (conditions P))
 (DD:derives G (Le d (ArithmeticOffsetSubstitutionSetup.source_bound (Q P))))
 (NI:derives G (numeral_fact P a i)) (BI:derives G (Le (Succ i) n)) (LK:derives G (look P D i A))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state P n D d E))
 (OU:derives G (off P Zero d (unary TVar a) u)) (OV:derives G (off P Zero d A V))
 (BU:derives G (Le u L)) (BN:derives G (Le (Add n d) L)):
 derives G (ArithmeticPrefixTypingSupport.support P L m C h (Add n d) E u V).
Proof. apply or_right,or_left;exact (shifted _ P L n D d E a i A u V M DD NI BI LK PF OU OV BU BN). Defined.
End ArithmeticOffsetIdentitySupport.
Print Assumptions ArithmeticOffsetIdentitySupport.shifted.
Print Assumptions ArithmeticOffsetIdentitySupport.rebase.
