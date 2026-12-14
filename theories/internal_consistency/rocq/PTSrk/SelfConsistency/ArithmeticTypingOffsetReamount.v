(** Reuse all numeric carriers and twenty-three helper tables at every
    amount below the reserved maximum. Construct only the amount-dependent
    context insertion relation again; its storage bound stays unchanged. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticFiniteSetActions ArithmeticOffsetContextParameters ArithmeticOffsetContextSyntax ArithmeticOffsetContextSetup
 ArithmeticOffsetContextConstructors ArithmeticOffsetContextCoding ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticStandardOffsetSetup.
Module ArithmeticTypingOffsetReamount.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Definition at_amount P a I:=TypingOffsetParameters (standards P) (src_bound P) (src_original P) (src_aux P)
 (scope_bound P) (scope_table P) (context_bound P) I (out_bound P) (out_original P) (out_aux_bound P) (out_aux P) a.
Lemma at_amount_rename f P a I : rename_parameters f (at_amount P a I)=
 at_amount (rename_parameters f P) (rename_term f a) (rename_term f I).
Proof. destruct P;reflexivity. Qed.
Lemma at_amount_subst f P a I : subst_parameters f (at_amount P a I)=
 at_amount (subst_parameters f P) (subst_term f a) (subst_term f I).
Proof. destruct P;reflexivity. Qed.
Lemma context_rename f P a I J : ArithmeticOffsetContextParameters.rename_parameters f (contexts (at_amount P a I))=
 contexts (at_amount (rename_parameters f P) (rename_term f a) J).
Proof. destruct P;reflexivity. Qed.
Definition context_ready G P a I (HP:derives G (conditions P))
 (HA:derives G (Le a (amount P))) :
 derives G (ArithmeticOffsetContextSetup.conditions (contexts (at_amount P a I))).
Proof.
 unfold ArithmeticOffsetContextSetup.conditions;apply and_intro.
 - exact (ArithmeticOffsetContextSetup.lookup_ready G (contexts P) (context_conditions G P HP)).
 - apply and_intro.
   + eapply transitive;[exact HA|exact (amount_input_bound G P HP)].
   + exact (ArithmeticOffsetContextSetup.head_capacity G (contexts P) (context_conditions G P HP)).
Defined.
Definition ready G P a I (HP:derives G (conditions P)) (HA:derives G (Le a (amount P)))
 (HI:derives G (ArithmeticOffsetContextSyntax.model (contexts (at_amount P a I)) I (Succ (context_bound P)))) :
 derives G (conditions (at_amount P a I)).
Proof.
 unfold conditions;apply and_intro;[(exact (standard_conditions G P HP))|].
 apply and_intro;[(exact (readback_preconditions G P HP))|].
 apply and_intro;[(exact (source_original G P HP))|].
 apply and_intro;[(exact (source_auxiliary G P HP))|].
 apply and_intro;[(exact HI)|].
 apply and_intro;[(exact (context_ready G P a I HP HA))|].
 apply and_intro;[(exact (context_room G P HP))|].
 apply and_intro;[(exact (context_coding G P HP))|].
 apply and_intro;[(exact (target_auxiliary G P HP))|].
 apply and_intro;[(exact (typing_scope_capacity G P HP))|].
 apply and_intro;[(exact (readback_scope_capacity G P HP))|].
 apply and_intro;[(exact (readback_input_capacity G P HP))|].
 apply and_intro;[(eapply transitive;[exact HA|exact (amount_capacity G P HP)])|].
 apply and_intro;[(exact (offset_context_capacity G P HP))|].
 apply and_intro;[(exact (substitution_capacity G P HP))|].
 apply and_intro;[(exact (normal_syntax_capacity G P HP))|].
 apply and_intro;[(exact (normal_auxiliary_capacity G P HP))|].
 apply and_intro;[(exact (readback_syntax_capacity G P HP))|].
 apply and_intro;[(exact (readback_auxiliary_capacity G P HP))|].
 apply and_intro;[(exact (original_auxiliary_capacity G P HP))|].
 apply and_intro;[(exact (typing_head_capacity G P HP))|].
 apply and_intro;[(exact (wf_head_capacity G P HP))|].
 apply eq_reflexivity.
Defined.
Definition package P a:=BEx (capacity (Succ (context_bound P)))
 (conditions (at_amount (rename_parameters Datatypes.S P) (shift_term a) (Var 0))).
Definition construct G P a (HP:derives G (conditions P)) (HA:derives G (Le a (amount P))) :
 derives G (package P a).
Proof.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite conditions_rename in PHP.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;cbn [rename_formula] in PHA.
 pose proof (ArithmeticOffsetContextSyntax.exists_model G (contexts (at_amount P a Zero)) (Succ (context_bound P))) as HExists.
 rewrite (context_rename Datatypes.S P a Zero (Var 0)) in HExists.
 eapply ex_elim;[exact HExists|].
 apply fresh_exists,and_intro;[eapply and_left;apply here|].
 eapply ready;[relax PHP|relax PHA|eapply and_right;apply here].
Defined.
End ArithmeticTypingOffsetReamount.
Print Assumptions ArithmeticTypingOffsetReamount.ready.
Print Assumptions ArithmeticTypingOffsetReamount.construct.
