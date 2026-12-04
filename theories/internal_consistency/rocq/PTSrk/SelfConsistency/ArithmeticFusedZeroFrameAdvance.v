(** Instantiate the normalized-typing induction hypothesis at the specific
    four models and environment shift produced by a binder transition. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingLocalConstructors
 ArithmeticFusedWorkerRow ArithmeticTypingOffsetParameters ArithmeticJointFrameSyntax ArithmeticJointWorkerState ArithmeticJointWorkerData
 ArithmeticJointWorkerReserve ArithmeticJointWorkerStorage ArithmeticSupportedLiftReserve ArithmeticSupportedLiftResult ArithmeticSupportedLiftInstances
 ArithmeticSupportedLiftModelResult ArithmeticLiftedEnvironmentSyntax ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroTypedApplication
 ArithmeticFusedZeroReentry ArithmeticTypedDestinationCarriers ArithmeticFusedTerminalEnvironment ArithmeticSupportedEnvironmentSyntax
 ArithmeticStructuralCallBounds.
Module ArithmeticFusedZeroFrameAdvance.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax
 ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Definition successor_model (v q:nat->term):=ArithmeticSupportedLiftInstances.output (worker v) (v 9) (v 10) q.
Definition next (v q:nat->term) X Y (j:nat):=let K:=successor_model v q in
 match j with 0=>syntax_bound K|1=>normal_bound K|2=>worker_bound K|3=>entry_bound K|
 4=>syntax_table K|5=>normal_table K|6=>worker_table K|7=>entry_table K|8=>Succ (v 8)|9=>ArithmeticJointWorkerData.logarithm (v 9)|
 10|11=>ArithmeticJointWorkerData.next_data (worker v) (v 9) (v 10)|12=>Succ (v 12)|13=>binary GExtend (v 13) X|_=>ArithmeticLiftedEnvironmentSyntax.lifted Y end.
Definition wflimit F:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Wf [data F;data F].
Section Enter.
Variables (G:list formula) (F:family) (v:nat->term) (k C A X Y a av AX Rk Nk Tk Ek:term).
Let q:=(fun j:nat=>match j with 0=>Rk|1=>Nk|2=>Tk|_=>Ek end).
Let N:=successor_model v q.
Let u:=next v q X Y.
Let U:=ArithmeticJointWorkerData.next_data (worker v) (v 9) (v 10).
Let Actx:=binary GExtend C A.
Let Xctx:=binary GExtend (v 13) X.
Hypothesis ready0:ready G F.
Hypothesis parent:derives G (state F v k C).
Hypothesis child:derives G (ArithmeticJointFrameSyntax.point (base F) (logarithm F) (depth F) (v 8) (origin F)
 (source_prefix F) (target_prefix F) (worker v) (v 9) (v 10) Zero (source_scope F) (source_context F) (target_scope F) (target_context F)
 (v 8) k C (v 12) (v 13) A X (v 14) Rk Nk Tk Ek).
Hypothesis lift:derives G (ArithmeticSupportedLiftResult.point (origin F) (source_prefix F) (target_prefix F) N U Zero
 (source_scope F) (source_context F) (target_scope F) (target_context F) (v 8) k C (v 12) (v 13) A X (v 14) Y).
Hypothesis domain:derives G (ArithmeticFusedZeroTypedApplication.point (classes F) (terminal F) (destination F) Zero
 k C (v 12) (v 13) (v 14) A (unary TSort a) X AX).
Hypothesis grade:derives G (ArithmeticFusedZeroTypedApplication.grade (destination F) a av).
Hypothesis wfroom:derives G (Le (wflimit F) (normal_bound (destination F))).
Let frame:=and_left _ _ _ child.
Let numerical:=and_left _ _ _ frame.
Let model:=and_left _ _ _ (and_right _ _ _ child).
Let iteration:=and_left _ _ _ (and_right _ _ _ numerical).
Let current_log:=ArithmeticJointWorkerState.logarithm _ N _ _ _ _ _ _ numerical.
Let data_bound:derives G (Le U (data F)):=ArithmeticJointWorkerReserve.field_limit G (logarithm F) (Succ (v 8)) (depth F)
 (ArithmeticJointWorkerData.logarithm (v 9)) U iteration current_log (ArithmeticJointWorkerState.context _ N _ _ _ _ _ _ numerical).
Let before_scope:derives G (ArithmeticTypedEnvironmentSyntax.scoped N (Succ (v 12)) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y))
 :=and_left _ _ _ (and_right _ _ _ lift).
Definition child_scope:derives G (Le (Succ (v 12)) (data F)).
Proof. eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope)
 [Succ (v 12);Succ k;ArithmeticLiftedEnvironmentSyntax.lifted Y] 0 before_scope)|exact data_bound]. Defined.
Definition child_context:derives G (Le Xctx (data F)).
Proof. eapply transitive;[eapply and_left;do 3 eapply and_right;exact frame|exact data_bound]. Defined.
Definition child_wf:derives G (ArithmeticFusedWorkerRow.wf (destination F) (Succ (v 12)) Xctx).
Proof.
 eapply ArithmeticTypingLocalConstructors.wf_extension;
 [exact (normal_model _ _ (ready0 destination_model))|exact (original_model _ _ (ready0 destination_model))|
 exact (ArithmeticFusedZeroTypedApplication.at_sort G (classes F) (terminal F) (destination F) Zero k C (v 12) (v 13) (v 14) A a X AX (ready0 terminal_model) domain)|
 eapply and_left;do 3 eapply and_right;exact domain|exact grade|].
 eapply transitive;[|exact wfroom];apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact child_scope|apply ArithmeticStructuralCallBounds.pair_monotone;[exact child_context|apply reflexive]].
Defined.
Definition child_state:derives G (state F u (Succ k) Actx).
Proof.
 apply and_intro;[exact frame|apply and_intro;[exact model|apply and_intro;[eapply and_right;exact lift|]]].
 apply and_intro;[eapply (ArithmeticFusedZeroBinderBudget.next_reserve G (worker v) (raw F) (v 9) (v 10) q);
 eapply and_left;do 3 eapply and_right;exact parent|].
 apply and_intro.
 - exact (ArithmeticFusedZeroBinderBudget.next G N (entry_size F) (v 8) (v 12) k (v 14) Y model
 (and_left _ _ _ lift) (ArithmeticFusedZeroFrameBounds.profile G F v k C parent)).
 - apply and_intro;[exact data_bound|exact child_wf].
Defined.
Definition shift_terminal:derives G (ArithmeticSupportedLiftResult.shifted (terminal F) (v 14) Y).
Proof.
 pose proof (terminal_cover G F u (Succ k) Actx ready0 child_state) as cov.
 eapply (ArithmeticTypedDestinationCarriers.worker G N (terminal F) ArithmeticHereditaryProgram.EnvShift [v 14;Y]);
 [exact model|exact (ready0 terminal_model)|eapply and_left;exact cov|eapply and_left;eapply and_right;exact cov|eapply and_left;exact lift].
Defined.
Hypothesis Hbox:derives G (Le (helpers F) (box F)).
Hypothesis Dbox:derives G (Le (data F) (box F)).
Hypothesis Ibox:derives G (Le (depth F) (box F)).
Hypothesis tables:forall j,j<4->derives G (Le (q j) (box F)).
Definition fields:forall j,j<15->derives G (Le (u j) (box F)).
Proof.
 pose proof (ArithmeticSupportedLiftReserve.helper_monotone G (base F) (logarithm F) (depth F) (Succ (v 8)) (depth F) iteration) as hi.
 pose proof (ArithmeticJointWorkerState.helpers _ N _ _ _ _ _ _ numerical) as hc.
 assert (hh:forall t,derives G (Le t (ArithmeticJointWorkerReserve.helper_limit (base F) (logarithm F) (depth F) (Succ (v 8))))->derives G (Le t (box F)))
 by (intros t Ht;eapply transitive;[exact Ht|eapply transitive;[exact hi|exact Hbox]]).
 assert (dd:forall t,derives G (Le t (data F))->derives G (Le t (box F))) by (intros t Ht;eapply transitive;eassumption).
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]]] J;try lia.
 - apply hh;eapply and_left;exact hc.
 - apply hh;eapply and_left;eapply and_right;exact hc.
 - apply dd;exact data_bound.
 - apply hh;do 2 eapply and_right;exact hc.
 - exact (tables 0 ltac:(lia)).
 - exact (tables 1 ltac:(lia)).
 - exact (tables 2 ltac:(lia)).
 - exact (tables 3 ltac:(lia)).
 - eapply transitive;[exact iteration|exact Ibox].
 - apply dd;exact (ArithmeticJointWorkerReserve.logarithm_limit G (logarithm F) (Succ (v 8)) (depth F)
 (ArithmeticJointWorkerData.logarithm (v 9)) iteration current_log).
 - apply dd;exact data_bound.
 - apply dd;exact data_bound.
 - apply dd;exact child_scope.
 - apply dd;exact child_context.
 - apply dd;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Succ (v 12);Succ k;ArithmeticLiftedEnvironmentSyntax.lifted Y] 2 before_scope)|exact data_bound].
Defined.
Definition under_binder t T (IH:derives G (spec F (Succ k) Actx t T))
 (V:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) (Succ k) t)):
 derives G (result F (Succ k) Actx t T (Succ (v 12)) Xctx (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof. exact (ArithmeticFusedZeroFrameActions.use G F u (Succ k) Actx t T fields IH child_state V). Defined.
End Enter.
End ArithmeticFusedZeroFrameAdvance.
Print Assumptions ArithmeticFusedZeroFrameAdvance.shift_terminal.
Print Assumptions ArithmeticFusedZeroFrameAdvance.under_binder.
