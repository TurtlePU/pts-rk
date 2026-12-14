(** Construct the literal insertion-at-zero witness from a typed normal
    declaration. Its raw context and well-formedness facts are also derived. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticContextInsertionScoping ArithmeticInsertionScopeSteps ArithmeticInsertionConstructors ArithmeticModelCarrier ArithmeticStructuralCallBounds ArithmeticAuxiliaryTypingConstructors ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier.
Module ArithmeticTypedInsertion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup ArithmeticTypingShiftModels.ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier.ArithmeticTypingShiftCarrier.
Definition context_fact G P op xs (HM:derives G (conditions P))
 (HF:derives G (fact (repl_table P) (Succ (repl_bound P)) op xs)) :
 derives G (fact (context_table P) (Succ (context_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (replacement_context_bound G P HM)
 (replacement_original G P HM) (context_original G P HM) HF). Defined.
Definition scope_extension G P n D A U (HM:derives G (conditions P))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;A;U])) :
 derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;binary GExtend D A]).
Proof.
 pose proof (typed_context G P n D A U HM HT) as HD.
 pose proof (typed_subject G P n D A U HM HT) as HA.
 eapply and_right;eapply (ArithmeticContextInsertionScoping.base_scoped G (context_bound P) (context_table P) (repl_bound P));
 [exact (context_original G P HM)|exact (context_capacity G P HM)|
 exact (ArithmeticInsertionScopeSteps.successor_length G _ _ n D HD)|
 apply reflects;exact (field_bound G _ _ Context [n;D] 1 HD)|
 apply reflects;exact (field_bound G _ _ Scope [n;A] 1 HA)|
 exact (context_fact G P Context _ HM HD)|exact (context_fact G P Scope _ HM HA)].
Defined.
Definition wf_extension G P n D A a av (HM:derives G (conditions P))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;A;unary TSort a]))
 (HA:derives G (fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]))
 (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
 (HD:derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;binary GExtend D A])) :
 derives G (fact (out_aux P) (Succ (out_aux_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [Succ n;binary GExtend D A]).
Proof.
 eapply ArithmeticAuxiliaryTypingConstructors.wf_extension;
 [exact (target_auxiliary G P HM)|exact (external_capacity G P HM)|
 exact (auxiliary_fact G P ArithmeticNormalizedProgram.Typing _ HM HT)|
 exact (auxiliary_fact G P ArithmeticNormalizedProgram.Normal _ HM HA)|exact (old_fact G P Natural _ HM HN)|].
 eapply transitive;[|exact (wf_capacity G P HM)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;
 [apply reflects;exact (field_bound G _ _ Context [Succ n;binary GExtend D A] 0 HD)|
 apply pair_monotone;[apply reflects;exact (field_bound G _ _ Context [Succ n;binary GExtend D A] 1 HD)|apply reflexive]]].
Defined.
Definition extension P n D A:=And
 (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D Zero (binary GExtend D A))
 (And (fact (context_table P) (Succ (context_bound P)) Context [Succ n;binary GExtend D A])
 (fact (out_aux P) (Succ (out_aux_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [Succ n;binary GExtend D A])).
Lemma extension_bounded P n D A : bounded (extension P n D A).
Proof. apply bounded_and;[apply ArithmeticContextInsertionSyntax.insertion_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma extension_rename P n D A f : rename_formula f (extension P n D A)=
 extension (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f A).
Proof. unfold extension;cbn [rename_formula];rewrite ArithmeticContextInsertionSyntax.insertion_rename,!fact_rename;
 cbn [map rename_term];rewrite !binary_rename;reflexivity. Qed.
Lemma extension_subst P n D A f : subst_formula f (extension P n D A)=
 extension (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f A).
Proof. unfold extension;cbn [subst_formula];rewrite ArithmeticContextInsertionSyntax.insertion_subst,!fact_subst;
 cbn [map subst_term];rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Definition construct G P n D A a av (HM:derives G (conditions P))
 (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;A;unary TSort a]))
 (HA:derives G (fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]))
 (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av])) : derives G (extension P n D A).
Proof.
 pose proof (scope_extension G P n D A (unary TSort a) HM HT) as HD.
 pose proof (wf_extension G P n D A a av HM HT HA HN HD) as HW.
 apply and_intro;[|apply and_intro;assumption].
 exact (and_left _ _ _ (ArithmeticInsertionConstructors.base G (insertion_parameters P) n D A
 (insertion_conditions G P HM) (typed_context G P n D A (unary TSort a) HM HT)
 (typed_subject G P n D A (unary TSort a) HM HT) HW)).
Defined.
End ArithmeticTypedInsertion.
Print Assumptions ArithmeticTypedInsertion.construct.
