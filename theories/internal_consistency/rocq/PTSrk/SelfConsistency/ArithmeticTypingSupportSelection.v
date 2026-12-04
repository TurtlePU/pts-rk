(** One preservation interface for full prefix support and support generated
    solely by original entries and retained binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup
 ArithmeticFixedOriginSyntax ArithmeticFixedOriginOperations ArithmeticPrefixVariableSyntax ArithmeticPrefixVariableConstructors
 ArithmeticPrefixVariableOperations ArithmeticPrefixTypingSupport ArithmeticRetainedTypingSupport.
Module ArithmeticTypingSupportSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Definition support (retained:bool) P L m D d n E u V:=if retained then
 ArithmeticRetainedTypingSupport.support P L m D d n E u V
 else ArithmeticPrefixTypingSupport.support P L m D d n E u V.
Section Mode.
Variable retained:bool.
Lemma support_bounded P L m D d n E u V:bounded (support retained P L m D d n E u V).
Proof. destruct retained;[eapply ArithmeticRetainedTypingSupport.support_bounded|eapply ArithmeticPrefixTypingSupport.support_bounded]; eassumption. Qed.
Lemma support_rename P L m D d n E u V f:rename_formula f (support retained P L m D d n E u V)=
 support retained (rename_parameters f P) (rename_term f L) (rename_term f m) (rename_term f D) (rename_term f d)
 (rename_term f n) (rename_term f E) (rename_term f u) (rename_term f V).
Proof. destruct retained;[eapply ArithmeticRetainedTypingSupport.support_rename|eapply ArithmeticPrefixTypingSupport.support_rename]; eassumption. Qed.
Lemma support_subst P L m D d n E u V f:subst_formula f (support retained P L m D d n E u V)=
 support retained (subst_parameters f P) (subst_term f L) (subst_term f m) (subst_term f D) (subst_term f d)
 (subst_term f n) (subst_term f E) (subst_term f u) (subst_term f V).
Proof. destruct retained;[eapply ArithmeticRetainedTypingSupport.support_subst|eapply ArithmeticPrefixTypingSupport.support_subst]; eassumption. Qed.
Definition forget G P L m D d n E u V (H:derives G (support retained P L m D d n E u V)):
 derives G (ArithmeticPrefixTypingSupport.support P L m D d n E u V).
Proof. destruct retained;[apply ArithmeticRetainedTypingSupport.forget;exact H|exact H]. Defined.
Definition initial G P L m D t A (HP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (HT:derives G (ArithmeticTypingOffsetOrigin.origin P m D t A)):
 derives G (support retained P L m D Zero m D t A).
Proof. destruct retained;[eapply ArithmeticRetainedTypingSupport.initial|eapply ArithmeticPrefixTypingSupport.initial]; eassumption. Defined.
Definition fresh G P L m D d n E A V (HP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (HE:derives G (fact (out_original P) (Succ (out_bound P)) Code [E]))
 (HS:derives G (ArithmeticTypingOffsetOrigin.shifted P Zero A V))
 (HN:derives G (Le (invoke Natural [Zero;Zero]) (out_bound P)))
 (HL:derives G (Le (invoke Lookup [binary GExtend E A;Zero;V]) (out_bound P)))
 (BU:derives G (Le (unary TVar Zero) L)) (BN:derives G (Le (Succ n) L)):
 derives G (support retained P L m D (Succ d) (Succ n) (binary GExtend E A) (unary TVar Zero) V).
Proof. destruct retained;[eapply ArithmeticRetainedTypingSupport.fresh|eapply ArithmeticPrefixTypingSupport.fresh]; eassumption. Defined.
Definition advance G P L Lnew m D d n E u V A z W (HP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (HE:derives G (support retained P L m D d n E u V))
 (HC:derives G (fact (out_original P) (Succ (out_bound P)) Code [A]))
 (HU:derives G (ArithmeticTypingOffsetOrigin.shifted P Zero u z))
 (HV:derives G (ArithmeticTypingOffsetOrigin.shifted P Zero V W))
 (HL:derives G (Le (invoke Lookup [binary GExtend E A;n;W]) (out_bound P)))
 (BZ:derives G (Le z Lnew)) (BN:derives G (Le (Succ n) Lnew)):
 derives G (support retained P Lnew m D (Succ d) (Succ n) (binary GExtend E A) z W).
Proof. destruct retained;[eapply ArithmeticRetainedTypingSupport.advance|eapply ArithmeticPrefixTypingSupport.advance]; eassumption. Defined.
End Mode.
End ArithmeticTypingSupportSelection.
Print Assumptions ArithmeticTypingSupportSelection.initial.
Print Assumptions ArithmeticTypingSupportSelection.fresh.
Print Assumptions ArithmeticTypingSupportSelection.advance.
