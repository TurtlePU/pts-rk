(** Explicit acyclic elementary carriers for every table used by iterated binder lifting. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticExponentLaws ArithmeticMultiplicationOrder ArithmeticFiniteSetActions ArithmeticCallBounds ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScopeOperations ArithmeticInterchangeCarrier ArithmeticOffsetEnvironmentBounds ArithmeticEnvironmentAppendSetup ArithmeticVariableListBounds ArithmeticIteratedEnvironmentSetup.
Module ArithmeticIteratedEnvironmentBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticExponentLaws.ArithmeticExponentLaws ArithmeticMultiplicationOrder.ArithmeticMultiplicationOrder ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticOffsetShiftEnvelopes.ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScopeOperations.ArithmeticOffsetScopeOperations ArithmeticInterchangeCarrier.ArithmeticInterchangeCarrier ArithmeticOffsetEnvironmentBounds.ArithmeticOffsetEnvironmentBounds ArithmeticEnvironmentAppendSetup.ArithmeticEnvironmentAppendSetup ArithmeticVariableListBounds.ArithmeticVariableListBounds ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Definition offset_limit B:=ArithmeticOffsetShiftEnvelopes.limit B.
Definition map_limit B W:=ArithmeticOffsetEnvironmentBounds.limit B W.
Definition shift_query V:=query EnvShift [V;V].
Definition completion_limit B W:=Add
 (Add (ArithmeticInterchangeCarrier.limit (offset_limit B)) (ArithmeticOffsetScopeOperations.limit (offset_limit B)))
 (Add (shift_query (map_limit B W)) (ArithmeticVariableListBounds.limit (Add W B))).
Definition append_limit B W:=ArithmeticEnvironmentAppendSetup.limit (completion_limit B W).
Definition target_limit B W:=Add (completion_limit B W) (Add (append_limit B W) (shift_query (append_limit B W))).
Lemma offset_limit_rename B f : rename_term f (offset_limit B)=offset_limit (rename_term f B).
Proof. unfold offset_limit;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename;reflexivity. Qed.
Lemma offset_limit_subst B f : subst_term f (offset_limit B)=offset_limit (subst_term f B).
Proof. unfold offset_limit;rewrite ArithmeticOffsetShiftEnvelopes.limit_subst;reflexivity. Qed.
Lemma map_limit_rename B W f : rename_term f (map_limit B W)=map_limit (rename_term f B) (rename_term f W).
Proof. unfold map_limit;rewrite ArithmeticOffsetEnvironmentBounds.limit_rename;reflexivity. Qed.
Lemma map_limit_subst B W f : subst_term f (map_limit B W)=map_limit (subst_term f B) (subst_term f W).
Proof. unfold map_limit;rewrite ArithmeticOffsetEnvironmentBounds.limit_subst;reflexivity. Qed.
Lemma shift_query_rename V f : rename_term f (shift_query V)=shift_query (rename_term f V).
Proof. unfold shift_query;unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma shift_query_subst V f : subst_term f (shift_query V)=shift_query (subst_term f V).
Proof. unfold shift_query;unfold query;rewrite invoke_subst;reflexivity. Qed.
Lemma interchange_limit_subst B f : subst_term f (ArithmeticInterchangeCarrier.limit B)=ArithmeticInterchangeCarrier.limit (subst_term f B).
Proof. unfold ArithmeticInterchangeCarrier.limit;rewrite invoke_subst;reflexivity. Qed.
Lemma scope_limit_subst B f : subst_term f (ArithmeticOffsetScopeOperations.limit B)=ArithmeticOffsetScopeOperations.limit (subst_term f B).
Proof. unfold ArithmeticOffsetScopeOperations.limit;rewrite invoke_subst;reflexivity. Qed.
Lemma completion_limit_rename B W f : rename_term f (completion_limit B W)=completion_limit (rename_term f B) (rename_term f W).
Proof. unfold completion_limit;cbn [rename_term];rewrite ArithmeticInterchangeCarrier.limit_rename,ArithmeticOffsetScopeOperations.limit_rename,shift_query_rename,ArithmeticVariableListBounds.limit_rename,!offset_limit_rename,map_limit_rename;reflexivity. Qed.
Lemma completion_limit_subst B W f : subst_term f (completion_limit B W)=completion_limit (subst_term f B) (subst_term f W).
Proof. unfold completion_limit;cbn [subst_term];rewrite interchange_limit_subst,scope_limit_subst,shift_query_subst,ArithmeticVariableListBounds.limit_subst,!offset_limit_subst,map_limit_subst;reflexivity. Qed.
Lemma append_limit_rename B W f : rename_term f (append_limit B W)=append_limit (rename_term f B) (rename_term f W).
Proof. unfold append_limit;rewrite ArithmeticEnvironmentAppendSetup.limit_rename,completion_limit_rename;reflexivity. Qed.
Lemma append_limit_subst B W f : subst_term f (append_limit B W)=append_limit (subst_term f B) (subst_term f W).
Proof. unfold append_limit;rewrite ArithmeticEnvironmentAppendSetup.limit_subst,completion_limit_subst;reflexivity. Qed.
Lemma target_limit_rename B W f : rename_term f (target_limit B W)=target_limit (rename_term f B) (rename_term f W).
Proof. unfold target_limit;cbn [rename_term];rewrite completion_limit_rename,append_limit_rename,shift_query_rename,append_limit_rename;reflexivity. Qed.
Lemma target_limit_subst B W f : subst_term f (target_limit B W)=target_limit (subst_term f B) (subst_term f W).
Proof. unfold target_limit;cbn [subst_term];rewrite completion_limit_subst,append_limit_subst,shift_query_subst,append_limit_subst;reflexivity. Qed.
Definition interchange_cover G B W : derives G (Le (ArithmeticInterchangeCarrier.limit (offset_limit B)) (completion_limit B W)).
Proof. eapply transitive;[apply extend_right|apply extend_right]. Defined.
Definition scope_cover G B W : derives G (Le (ArithmeticOffsetScopeOperations.limit (offset_limit B)) (completion_limit B W)).
Proof. eapply transitive;[apply extend_left|apply extend_right]. Defined.
Definition map_shift_cover G B W : derives G (Le (shift_query (map_limit B W)) (completion_limit B W)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition identity_cover G B W : derives G (Le (ArithmeticVariableListBounds.limit (Add W B)) (completion_limit B W)).
Proof. eapply transitive;[apply extend_left|apply extend_left]. Defined.
Definition map_cover G B W : derives G (Le (map_limit B W) (completion_limit B W)).
Proof. eapply transitive;[exact (call_field G (slot EnvShift) [map_limit B W;map_limit B W] 0)|apply map_shift_cover]. Defined.
Definition offset_cover G B W : derives G (Le (offset_limit B) (completion_limit B W)).
Proof. eapply transitive;[exact (call_field G Shift [offset_limit B;offset_limit B;offset_limit B] 0)|apply interchange_cover]. Defined.
Definition completion_cover G B W : derives G (Le (completion_limit B W) (target_limit B W)).
Proof. apply extend_right. Defined.
Definition append_cover G B W : derives G (Le (append_limit B W) (target_limit B W)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition append_shift_cover G B W : derives G (Le (shift_query (append_limit B W)) (target_limit B W)).
Proof. eapply transitive;[apply extend_left|apply extend_left]. Defined.
Definition capacity_monotone G V Z (H:derives G (Le V Z)) : derives G (Le (capacity (Succ V)) (capacity (Succ Z))).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_monotone;exact H. Defined.
Definition instance B W R T A O S U M F V I:=IteratedEnvironmentParameters B W R T (offset_limit B) A O
 (completion_limit B W) S U (map_limit B W) M (append_limit B W) F (target_limit B W) V I.
Lemma instance_rename B W R T A O S U M F V I f : rename_parameters f (instance B W R T A O S U M F V I)=instance
 (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T) (rename_term f A) (rename_term f O)
 (rename_term f S) (rename_term f U) (rename_term f M) (rename_term f F) (rename_term f V) (rename_term f I).
Proof. unfold instance,rename_parameters,map_parameters;cbn [base_bound source_bound base_table source_table offset_bound syntax_table offset_table completion_bound completion_table completion_worker map_bound map_table append_bound append_table target_bound target_table identity_table];
 rewrite offset_limit_rename,completion_limit_rename,map_limit_rename,append_limit_rename,target_limit_rename;reflexivity. Qed.
Lemma instance_subst B W R T A O S U M F V I f : subst_parameters f (instance B W R T A O S U M F V I)=instance
 (subst_term f B) (subst_term f W) (subst_term f R) (subst_term f T) (subst_term f A) (subst_term f O)
 (subst_term f S) (subst_term f U) (subst_term f M) (subst_term f F) (subst_term f V) (subst_term f I).
Proof. unfold instance,subst_parameters,map_parameters;cbn [base_bound source_bound base_table source_table offset_bound syntax_table offset_table completion_bound completion_table completion_worker map_bound map_table append_bound append_table target_bound target_table identity_table];
 rewrite offset_limit_subst,completion_limit_subst,map_limit_subst,append_limit_subst,target_limit_subst;reflexivity. Qed.
End ArithmeticIteratedEnvironmentBounds.
Print Assumptions ArithmeticIteratedEnvironmentBounds.offset_cover.
Print Assumptions ArithmeticIteratedEnvironmentBounds.append_shift_cover.
