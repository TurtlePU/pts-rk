(** The two constructive kinds of typed prefix entry. Fixed origins retain
    direct offsets; new variables retain original lookup evidence. Both
    advance through the SAME actual shifts and use fixed helper carriers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticModelCarrier ArithmeticFactTransport
 ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetOrigin ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetResults
 ArithmeticPrefixVariableSyntax ArithmeticPrefixVariableConstructors ArithmeticPrefixVariableTransport ArithmeticPrefixVariableOperations
 ArithmeticFixedOriginSyntax ArithmeticFixedOriginOperations ArithmeticFixedOriginInterpretation ArithmeticFusedFutureTyping ArithmeticFusedFutureEntry.
Module ArithmeticPrefixTypingSupport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Definition support P L m D d n E u V:=Or (ArithmeticFixedOriginSyntax.entry P m D d u V)
 (Or (ArithmeticPrefixVariableSyntax.entry (out_bound P) (out_original P) L n E u V) (ArithmeticFusedFutureEntry.entry P m D d u V)).
Lemma support_bounded P L m D d n E u V : bounded (support P L m D d n E u V).
Proof. unfold support;apply bounded_or;[apply ArithmeticFixedOriginSyntax.entry_bounded|apply bounded_or;[apply ArithmeticPrefixVariableSyntax.entry_bounded|apply ArithmeticFusedFutureEntry.entry_bounded]]. Qed.
Lemma support_rename P L m D d n E u V f : rename_formula f (support P L m D d n E u V)=
 support (rename_parameters f P) (rename_term f L) (rename_term f m) (rename_term f D) (rename_term f d)
 (rename_term f n) (rename_term f E) (rename_term f u) (rename_term f V).
Proof. unfold support;cbn [rename_formula];rewrite ArithmeticFixedOriginSyntax.entry_rename,ArithmeticPrefixVariableSyntax.entry_rename,ArithmeticFusedFutureEntry.entry_ren;reflexivity. Qed.
Lemma support_subst P L m D d n E u V f : subst_formula f (support P L m D d n E u V)=
 support (subst_parameters f P) (subst_term f L) (subst_term f m) (subst_term f D) (subst_term f d)
 (subst_term f n) (subst_term f E) (subst_term f u) (subst_term f V).
Proof. unfold support;cbn [subst_formula];rewrite ArithmeticFixedOriginSyntax.entry_subst,ArithmeticPrefixVariableSyntax.entry_subst,ArithmeticFusedFutureEntry.entry_sub;reflexivity. Qed.
Definition computed G P L m D t A (HP:derives G (conditions P)) (BT:derives G (Le t (src_bound P))) (BA:derives G (Le A (src_bound P)))
 (ST:derives G (ArithmeticTypingOffsetOrigin.type_scope P m t)) (SA:derives G (ArithmeticTypingOffsetOrigin.type_scope P m A))
 (future:derives G (ArithmeticFusedFutureTyping.all_prefixes P (ArithmeticFusedFutureEntry.readout P) m D t A)):
 derives G (support P L m D Zero m D t A).
Proof. apply or_right,or_right;eapply ArithmeticFusedFutureEntry.install;assumption. Defined.
Definition original_shift G P k t u (HP:derives G (conditions P))
 (HS:derives G (ArithmeticTypingOffsetOrigin.shifted P k t u)) :
 derives G (fact (out_original P) (Succ (out_bound P)) Shift [k;t;u]).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Shift [k;t;u]
 (ArithmeticTypingOffsetInsertion.raw_target G P HP)
 (ArithmeticOffsetSubstitutionSetup.raw_source_model G (substitutions P) (substitution_conditions G P HP))
 (target_original G P HP) HS). Defined.
Definition initial G P L m D t A (HP:derives G (conditions P))
 (HT:derives G (ArithmeticTypingOffsetOrigin.origin P m D t A)) :
 derives G (support P L m D Zero m D t A).
Proof. apply or_left;exact (ArithmeticFixedOriginOperations.initial G P m D t A HP HT). Defined.
Definition fresh G P L m D d n E A V (HP:derives G (conditions P))
 (HE:derives G (fact (out_original P) (Succ (out_bound P)) Code [E]))
 (HS:derives G (ArithmeticTypingOffsetOrigin.shifted P Zero A V))
 (HN:derives G (Le (invoke Natural [Zero;Zero]) (out_bound P)))
 (HL:derives G (Le (invoke Lookup [binary GExtend E A;Zero;V]) (out_bound P)))
 (BU:derives G (Le (unary TVar Zero) L)) (BN:derives G (Le (Succ n) L)) :
 derives G (support P L m D (Succ d) (Succ n) (binary GExtend E A) (unary TVar Zero) V).
Proof. apply or_right,or_left;eapply ArithmeticPrefixVariableSyntax.introduce;[exact BU|exact BN|].
 exact (ArithmeticPrefixVariableConstructors.initial G (out_bound P) (out_original P) n E A V
 (target_original G P HP) HE (original_shift G P Zero A V HP HS) HN HL). Defined.
Definition advance G P L Lnew m D d n E u V A z W (HP:derives G (conditions P))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (HE:derives G (support P L m D d n E u V))
 (HC:derives G (fact (out_original P) (Succ (out_bound P)) Code [A]))
 (HU:derives G (ArithmeticTypingOffsetOrigin.shifted P Zero u z))
 (HV:derives G (ArithmeticTypingOffsetOrigin.shifted P Zero V W))
 (HL:derives G (Le (invoke Lookup [binary GExtend E A;n;W]) (out_bound P)))
 (BZ:derives G (Le z Lnew)) (BN:derives G (Le (Succ n) Lnew)) :
 derives G (support P Lnew m D (Succ d) (Succ n) (binary GExtend E A) z W).
Proof.
 eapply or_elim;[exact HE|apply or_left|apply or_right].
 - eapply ArithmeticFixedOriginOperations.advance;
   [apply under;exact HP|apply under;exact HD|apply here|apply under;exact HU|apply under;exact HV].
 - eapply or_elim;[apply here|apply or_left|apply or_right].
   + eapply ArithmeticPrefixVariableOperations.advance;
     [do 2 apply under;exact (target_original G P HP)|apply here|do 2 apply under;exact HC|
      do 2 apply under;exact (original_shift G P Zero V W HP HV)|do 2 apply under;exact (original_shift G P Zero u z HP HU)|
      do 2 apply under;exact HL|do 2 apply under;exact BZ|do 2 apply under;exact BN].
   + eapply ArithmeticFusedFutureEntry.advance;[do 2 apply under;exact HP|do 2 apply under;exact HD|apply here|do 2 apply under;exact HU|do 2 apply under;exact HV].
Defined.
Definition typed G P L m D d n E u V (HP:derives G (conditions P))
 (HA:derives G (Le d (amount P))) (HN:derives G (Eq n (Add m d)))
 (HS:derives G (ArithmeticTypedOffsetPrefix.state P m D d E))
 (HB:derives G (Le E (ArithmeticFixedOriginInterpretation.seed P)))
 (HE:derives G (support P L m D d n E u V))
 (HH:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;E;u;V]) (out_aux_bound P))) :
 derives G (ArithmeticNormalizedFacts.fact (out_aux P) (Succ (out_aux_bound P)) ArithmeticNormalizedProgram.Typing [n;E;u;V]).
Proof.
 eapply or_elim;[exact HE| |].
 - eapply and_right.
   eapply ArithmeticTypingOffsetResults.depth_equal;[apply under,symmetry;exact HN|].
   eapply ArithmeticFixedOriginInterpretation.typed;
   [apply under;exact HP|apply under;exact HA|apply under;exact HS|apply under;exact HB|apply here].
 - eapply or_elim;[apply here| |].
   + eapply ArithmeticPrefixVariableTransport.typed;
     [do 2 apply under;exact (target_auxiliary G P HP)|do 2 apply under;exact (original_auxiliary_capacity G P HP)| |apply here|do 2 apply under;exact HH].
     eapply ArithmeticFactTransport.transport;
     [|do 2 apply under;eapply and_left;do 2 eapply and_right;exact HS].
     split;[do 2 apply under;apply symmetry;exact HN|split;[apply eq_reflexivity|exact tt]].
   + eapply (ArithmeticFusedFutureEntry.at_prefix _ P m D d n E u V);[apply here|do 2 apply under;exact HA|do 2 apply under;exact HN|do 2 apply under;exact HS|do 2 apply under;exact HB].
Defined.
End ArithmeticPrefixTypingSupport.
Print Assumptions ArithmeticPrefixTypingSupport.advance.
Print Assumptions ArithmeticPrefixTypingSupport.typed.
