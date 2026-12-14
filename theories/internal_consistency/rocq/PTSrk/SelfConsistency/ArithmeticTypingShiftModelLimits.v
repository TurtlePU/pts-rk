(** Acyclic elementary bounds and the actual typing-shift parameter instance. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticTypingShiftSetup ArithmeticTypingShiftModelActions ArithmeticReadbackScopeBounds ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticInsertionBaseSyntax ArithmeticContextInsertionSyntax ArithmeticFiniteSetActions.
Module ArithmeticTypingShiftModelLimits.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup ArithmeticTypingShiftModelActions.ArithmeticTypingShiftModelActions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition scope_limit B:=ArithmeticReadbackScopeBounds.limit B B.
Lemma scope_limit_rename B f : rename_term f (scope_limit B)=scope_limit (rename_term f B).
Proof. unfold scope_limit;cbn [rename_term];rewrite !ArithmeticReadbackScopeBounds.limit_rename;reflexivity. Qed.
Lemma scope_limit_subst B f : subst_term f (scope_limit B)=scope_limit (subst_term f B).
Proof. unfold scope_limit;cbn [subst_term];rewrite !ArithmeticReadbackScopeBounds.limit_subst;reflexivity. Qed.
Definition replacement_limit B:=Add (ArithmeticScopeCarrier.scope_limit (scope_limit B)) (ArithmeticScopeCarrier.scope_limit (Add B B)).
Lemma replacement_limit_rename B f : rename_term f (replacement_limit B)=replacement_limit (rename_term f B).
Proof. unfold replacement_limit;cbn [rename_term];rewrite !ArithmeticScopeCarrier.scope_limit_rename,!scope_limit_rename;reflexivity. Qed.
Lemma replacement_limit_subst B f : subst_term f (replacement_limit B)=replacement_limit (subst_term f B).
Proof. unfold replacement_limit;cbn [subst_term];rewrite !ArithmeticScopeCarrier.scope_limit_subst,!scope_limit_subst;reflexivity. Qed.
Definition lookup_limit B:=ArithmeticScopeCarrier.scope_limit (replacement_limit B).
Lemma lookup_limit_rename B f : rename_term f (lookup_limit B)=lookup_limit (rename_term f B).
Proof. unfold lookup_limit;cbn [rename_term];rewrite !ArithmeticScopeCarrier.scope_limit_rename,!replacement_limit_rename;reflexivity. Qed.
Lemma lookup_limit_subst B f : subst_term f (lookup_limit B)=lookup_limit (subst_term f B).
Proof. unfold lookup_limit;cbn [subst_term];rewrite !ArithmeticScopeCarrier.scope_limit_subst,!replacement_limit_subst;reflexivity. Qed.
Definition shift_limit B:=ArithmeticShiftEnvelopes.limit (lookup_limit B).
Lemma shift_limit_rename B f : rename_term f (shift_limit B)=shift_limit (rename_term f B).
Proof. unfold shift_limit;cbn [rename_term];rewrite !ArithmeticShiftEnvelopes.limit_rename,!lookup_limit_rename;reflexivity. Qed.
Lemma shift_limit_subst B f : subst_term f (shift_limit B)=shift_limit (subst_term f B).
Proof. unfold shift_limit;cbn [subst_term];rewrite !ArithmeticShiftEnvelopes.limit_subst,!lookup_limit_subst;reflexivity. Qed.
Definition context_limit B:=Add (shift_limit B) (ArithmeticContextInsertionBounds.limit (replacement_limit B)).
Lemma context_limit_rename B f : rename_term f (context_limit B)=context_limit (rename_term f B).
Proof. unfold context_limit;cbn [rename_term];rewrite !shift_limit_rename,!ArithmeticContextInsertionBounds.limit_rename,!replacement_limit_rename;reflexivity. Qed.
Lemma context_limit_subst B f : subst_term f (context_limit B)=context_limit (subst_term f B).
Proof. unfold context_limit;cbn [subst_term];rewrite !shift_limit_subst,!ArithmeticContextInsertionBounds.limit_subst,!replacement_limit_subst;reflexivity. Qed.
Definition output_limit B:=original_limit (shift_limit B) (context_limit B).
Lemma output_limit_rename B f : rename_term f (output_limit B)=output_limit (rename_term f B).
Proof. unfold output_limit;cbn [rename_term];rewrite !original_limit_rename,!shift_limit_rename,!context_limit_rename;reflexivity. Qed.
Lemma output_limit_subst B f : subst_term f (output_limit B)=output_limit (subst_term f B).
Proof. unfold output_limit;cbn [subst_term];rewrite !original_limit_subst,!shift_limit_subst,!context_limit_subst;reflexivity. Qed.
Definition typing_limit B:=auxiliary_limit B (shift_limit B) (context_limit B) (output_limit B).
Lemma typing_limit_rename B f : rename_term f (typing_limit B)=typing_limit (rename_term f B).
Proof. unfold typing_limit;cbn [rename_term];rewrite !auxiliary_limit_rename,!shift_limit_rename,!context_limit_rename,!output_limit_rename;reflexivity. Qed.
Lemma typing_limit_subst B f : subst_term f (typing_limit B)=typing_limit (subst_term f B).
Proof. unfold typing_limit;cbn [subst_term];rewrite !auxiliary_limit_subst,!shift_limit_subst,!context_limit_subst,!output_limit_subst;reflexivity. Qed.
Definition model_limit B:=(Add (scope_limit B) (Add (replacement_limit B) (Add (lookup_limit B) (Add (shift_limit B) (Add (context_limit B) (Add (output_limit B) (typing_limit B))))))).
Lemma model_limit_rename B f : rename_term f (model_limit B)=model_limit (rename_term f B).
Proof. unfold model_limit;cbn [rename_term];rewrite !scope_limit_rename,!replacement_limit_rename,!lookup_limit_rename,!shift_limit_rename,!context_limit_rename,!output_limit_rename,!typing_limit_rename;reflexivity. Qed.
Lemma model_limit_subst B f : subst_term f (model_limit B)=model_limit (subst_term f B).
Proof. unfold model_limit;cbn [subst_term];rewrite !scope_limit_subst,!replacement_limit_subst,!lookup_limit_subst,!shift_limit_subst,!context_limit_subst,!output_limit_subst,!typing_limit_subst;reflexivity. Qed.
Ltac sum_cover := first [apply reflexive|apply extend_right|apply ArithmeticDigitBounds.extend_left|
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left];sum_cover].
Definition instance B R T S P L H C O A F I:=TypingShiftParameters B R T
 (scope_limit B) S (replacement_limit B) P (lookup_limit B) L (shift_limit B) H
 (context_limit B) C (output_limit B) O (typing_limit B) A F I.
Lemma instance_rename B R T S P L H C O A F I f : rename_parameters f (instance B R T S P L H C O A F I)=
 instance (rename_term f B) (rename_term f R) (rename_term f T) (rename_term f S) (rename_term f P) (rename_term f L) (rename_term f H) (rename_term f C) (rename_term f O) (rename_term f A) (rename_term f F) (rename_term f I).
Proof. unfold instance,rename_parameters,map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table];rewrite !scope_limit_rename,!replacement_limit_rename,!lookup_limit_rename,!shift_limit_rename,!context_limit_rename,!output_limit_rename,!typing_limit_rename;reflexivity. Qed.
Lemma instance_subst B R T S P L H C O A F I f : subst_parameters f (instance B R T S P L H C O A F I)=
 instance (subst_term f B) (subst_term f R) (subst_term f T) (subst_term f S) (subst_term f P) (subst_term f L) (subst_term f H) (subst_term f C) (subst_term f O) (subst_term f A) (subst_term f F) (subst_term f I).
Proof. unfold instance,subst_parameters,map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table];rewrite !scope_limit_subst,!replacement_limit_subst,!lookup_limit_subst,!shift_limit_subst,!context_limit_subst,!output_limit_subst,!typing_limit_subst;reflexivity. Qed.
Definition ready G B R T S P L H C O A F I
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
 (MS:derives G (ArithmeticCheckerFacts.model (scope_limit B) S (Succ (scope_limit B))))
 (MP:derives G (ArithmeticCheckerFacts.model (replacement_limit B) P (Succ (replacement_limit B))))
 (ML:derives G (ArithmeticCheckerFacts.model (lookup_limit B) L (Succ (lookup_limit B))))
 (MH:derives G (ArithmeticCheckerFacts.model (shift_limit B) H (Succ (shift_limit B))))
 (MC:derives G (ArithmeticCheckerFacts.model (context_limit B) C (Succ (context_limit B))))
 (MO:derives G (ArithmeticCheckerFacts.model (output_limit B) O (Succ (output_limit B))))
 (MA:derives G (ArithmeticNormalizedFacts.model (typing_limit B) O (Succ (output_limit B)) A (Succ (typing_limit B))))
 (MF:derives G (ArithmeticInsertionBaseSyntax.table (replacement_limit B) (context_limit B) C (typing_limit B) A F))
 (MI:derives G (ArithmeticContextInsertionSyntax.model (context_limit B) H (Succ (shift_limit B)) F (Succ (typing_limit B)) I (Succ (context_limit B))))
: derives G (conditions (instance B R T S P L H C O A F I)).
Proof.
 unfold conditions,instance;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table].
 apply and_intro;[exact MR|].
 apply and_intro;[exact MT|].
 apply and_intro;[exact MS|].
 apply and_intro;[exact MP|].
 apply and_intro;[exact ML|].
 apply and_intro;[exact MH|].
 apply and_intro;[exact MC|].
 apply and_intro;[exact MO|].
 apply and_intro;[exact MA|].
 apply and_intro;[exact MF|].
 apply and_intro;[exact MI|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[unfold replacement_limit;apply extend_right|].
 apply and_intro;[unfold replacement_limit;apply ArithmeticDigitBounds.extend_left|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[unfold context_limit;apply extend_right|].
 apply and_intro;[unfold context_limit;apply ArithmeticDigitBounds.extend_left|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[apply reflexive|apply eq_reflexivity].
Defined.
End ArithmeticTypingShiftModelLimits.
Print Assumptions ArithmeticTypingShiftModelLimits.ready.
