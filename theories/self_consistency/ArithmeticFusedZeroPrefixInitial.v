(** Enter zero-rank typing at existing prefix tables. The compact worker,
    captured environment and destination Wf are actual witnesses; their
    numerical reservations are independent of the prefixes' allocation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticNumericEnvelopes ArithmeticRelativeModelCarrier ArithmeticTypingOffsetParameters ArithmeticTypedOffsetPrefix ArithmeticTypedOffsetPrefixRebase
 ArithmeticJointWorkerReserve ArithmeticJointWorkerState ArithmeticSupportedLiftReserve ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedWorkerRow ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroReentry ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroInitialFrame ArithmeticFusedZeroTotality.
Module ArithmeticFusedZeroPrefixInitial.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Local Abbreviation fields:=ArithmeticFusedZeroInitialFrame.fields.
Local Abbreviation log_start:=ArithmeticFusedZeroInitialFrame.log_start.
Definition restart_fields K L U C n D E i:=match i with
 |0=>syntax_bound K|1=>normal_bound K|2=>worker_bound K|3=>entry_bound K
 |4=>syntax_table K|5=>normal_table K|6=>worker_table K|7=>entry_table K|8=>Zero
 |9=>U|10=>C|11=>L|12=>n|13=>D|_=>E end.
Definition from_numerical G F K L E U C (M:ready G F)
 (OB:normal_bound (destination F)=ArithmeticTypingOffsetParameters.out_aux_bound (target_prefix F))
 (OT:normal_table (destination F)=ArithmeticTypingOffsetParameters.out_aux (target_prefix F))
 (MK:derives G (conditions K))
 (NU:derives G (ArithmeticJointWorkerState.state K (base F) (logarithm F) (depth F) Zero U C))
 (BC:derives G (Le (source_context F) C)) (BD:derives G (Le (target_context F) C))
 (RES:derives G (ArithmeticFusedZeroReentry.reserve K (raw F)))
 (PR:derives G (ArithmeticFusedZeroBinderBudget.profile (entry_size F) Zero (target_scope F) (source_scope F) E))
 (BL:derives G (Le L (worker_bound K)))
 (SW:derives G (fact (ArithmeticTypingOffsetParameters.src_aux (source_prefix F))
 (Succ (ArithmeticTypingOffsetParameters.src_bound (source_prefix F))) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [source_scope F;source_context F]))
 (TS:derives G (fact (ArithmeticTypingOffsetParameters.scope_table (target_prefix F))
 (Succ (ArithmeticTypingOffsetParameters.scope_bound (target_prefix F))) Context [target_scope F;target_context F]))
 (WF:derives G (ArithmeticFusedWorkerRow.wf (destination F) (target_scope F) (target_context F)))
 (EG:derives G (ArithmeticSupportedEnvironmentSyntax.environment (origin F) (source_prefix F) (target_prefix F)
 K L Zero (source_scope F) (source_context F) (target_scope F) (target_context F) Zero
 (source_scope F) (source_context F) (target_scope F) (target_context F) E)):
 derives G (state F (restart_fields K L U C (target_scope F) (target_context F) E) (source_scope F) (source_context F)).
Proof.
 apply and_intro.
 - apply and_intro;[exact NU|apply and_intro;[apply reflexive|]].
   apply and_intro;[exact BC|apply and_intro;[exact BD|]].
   apply and_intro;[apply symmetry,arithmetic,addition_zero|].
   apply and_intro;[apply symmetry,arithmetic,addition_zero|apply and_intro].
   + exact (ArithmeticTypedOffsetPrefix.initial _ _ _ _ (M source_offsets) SW).
   + assert (WQ:derives G (fact (ArithmeticTypingOffsetParameters.out_aux (target_prefix F))
      (Succ (ArithmeticTypingOffsetParameters.out_aux_bound (target_prefix F)))
      (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [target_scope F;target_context F])).
     { unfold ArithmeticFusedWorkerRow.wf in WF;rewrite OB,OT in WF;exact WF. }
     exact (ArithmeticTypedOffsetPrefixRebase.initial _ _ _ _ (M target_offsets) TS WQ).
 - apply and_intro;[exact MK|apply and_intro;[exact EG|apply and_intro;[exact RES|apply and_intro;[exact PR|apply and_intro;[|exact WF]]]]].
   eapply transitive;[exact BL|eapply ArithmeticJointWorkerReserve.field_limit].
   + apply zero.
   + exact (ArithmeticJointWorkerState.logarithm _ _ _ _ _ _ _ _ NU).
   + exact (ArithmeticJointWorkerState.worker _ _ _ _ _ _ _ _ NU).
Defined.
Section Initial.
Context (G:list formula) (F:family) (K:parameters) (L E:term) (M:ready G F)
 (OB:normal_bound (destination F)=ArithmeticTypingOffsetParameters.out_aux_bound (target_prefix F))
 (OT:normal_table (destination F)=ArithmeticTypingOffsetParameters.out_aux (target_prefix F))
 (MK:derives G (conditions K))
 (LG:derives G (Le (ArithmeticNumericEnvelopes.ambient (log_start (worker_bound K) (source_context F) (target_context F))) (logarithm F)))
 (SB:derives G (Le (syntax_bound K) (base F)))
 (NB:derives G (Le (normal_bound K) (base F)))
 (IB:derives G (Le (entry_bound K) (base F)))
 (RES:derives G (ArithmeticFusedZeroReentry.reserve K (raw F)))
 (BK:derives G (Le (source_scope F) (entry_size F))) (BN:derives G (Le (target_scope F) (entry_size F)))
 (BE:derives G (Le E (entry_size F))) (BL:derives G (Le L (worker_bound K)))
 (SW:derives G (fact (ArithmeticTypingOffsetParameters.src_aux (source_prefix F))
 (Succ (ArithmeticTypingOffsetParameters.src_bound (source_prefix F))) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [source_scope F;source_context F]))
 (TS:derives G (fact (ArithmeticTypingOffsetParameters.scope_table (target_prefix F))
 (Succ (ArithmeticTypingOffsetParameters.scope_bound (target_prefix F))) Context [target_scope F;target_context F]))
 (WF:derives G (ArithmeticFusedWorkerRow.wf (destination F) (target_scope F) (target_context F)))
 (EG:derives G (ArithmeticSupportedEnvironmentSyntax.environment (origin F) (source_prefix F) (target_prefix F)
 K L Zero (source_scope F) (source_context F) (target_scope F) (target_context F) Zero
 (source_scope F) (source_context F) (target_scope F) (target_context F) E)).
Let v:=fields K (source_context F) L (target_scope F) (target_context F) E.
Definition from_profile
 (PR:derives G (ArithmeticFusedZeroBinderBudget.profile (entry_size F) Zero (target_scope F) (source_scope F) E)):
 derives G (state F v (source_scope F) (source_context F)).
Proof.
 pose proof (ArithmeticFusedZeroInitialFrame.numerical G K (base F) (logarithm F) (depth F)
 (source_context F) (target_context F) LG SB NB IB) as NU.
 change (derives G (state F (restart_fields K L (log_start (worker_bound K) (source_context F) (target_context F))
 (Add (source_context F) (target_context F)) (target_scope F) (target_context F) E) (source_scope F) (source_context F))).
 eapply from_numerical;[exact M|exact OB|exact OT|exact MK|exact NU|apply ArithmeticAdditionCancellation.extend_right|
 apply ArithmeticDigitBounds.extend_left|exact RES|exact PR|exact BL|exact SW|exact TS|exact WF|exact EG].
Defined.
Definition initial:derives G (state F v (source_scope F) (source_context F)).
Proof. exact (from_profile (ArithmeticFusedZeroBinderBudget.initial _ _ _ _ _ BN BK BE)). Defined.
End Initial.
Definition bounded_fields G F v k C (Z:derives G (state F v k C))
 (BH:derives G (Le (helpers F) (box F))) (BD:derives G (Le (data F) (box F))) (BT:derives G (Le (depth F) (box F)))
 (tables:forall i,4<=i->i<8->derives G (Le (v i) (box F))):forall i,i<15->derives G (Le (v i) (box F)).
Proof.
 pose proof (ArithmeticFusedZeroFrameBounds.numerical _ _ _ _ _ Z) as NU.
 pose proof (within _ _ _ _ _ Z) as D.
 pose proof (ArithmeticJointWorkerState.helpers _ _ _ _ _ _ _ _ NU) as HH.
 pose proof (ArithmeticSupportedLiftReserve.helper_monotone G (base F) (logarithm F) (depth F) (v 8) (depth F) D) as LI.
 pose proof (transitive _ _ _ _ LI BH) as HB.
 pose proof (local_worker _ _ _ _ _ Z) as WW.
 pose proof (transitive _ _ _ _ WW BD) as WB.
 intros i Hi;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]];try lia;try (apply tables;lia).
 - eapply transitive;[eapply and_left;exact HH|exact HB].
 - eapply transitive;[eapply and_left;eapply and_right;exact HH|exact HB].
 - exact WB.
 - eapply transitive;[do 2 eapply and_right;exact HH|exact HB].
 - exact (transitive _ _ _ _ D BT).
 - eapply transitive;[eapply ArithmeticJointWorkerReserve.logarithm_limit;[exact D|exact (ArithmeticJointWorkerState.logarithm _ _ _ _ _ _ _ _ NU)]|exact BD].
 - exact (transitive _ _ _ _ (local_context _ _ _ _ _ Z) BD).
 - exact (transitive _ _ _ _ (entry_bound_data _ _ _ _ _ Z) BD).
 - exact (transitive _ _ _ _ (target_scope_bound _ _ _ _ _ Z) BD).
 - exact (transitive _ _ _ _ (target_context_bound _ _ _ _ _ Z) BD).
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope)
 [v 12;k;v 14] 2 (and_left _ _ _ (environment _ _ _ _ _ Z)))|exact WB].
Defined.
Definition total_normal G F (M:ready G F) (P:provider G F) v k C t A
 (BH:derives G (Le (helpers F) (box F))) (BD:derives G (Le (data F) (box F))) (BT:derives G (Le (depth F) (box F)))
 (Z:derives G (state F v k C))
 (tables:forall i,4<=i->i<8->derives G (Le (v i) (box F)))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin F) k C t A))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) k t)):
 derives G (result F k C t A (v 12) (v 13) (v 14)).
Proof.
 exact (ArithmeticFusedZeroTotality.at_frame G F M P BD v k C t A (bounded_fields G F v k C Z BH BD BT tables) TY NF Z).
Defined.
Definition total G F (M:ready G F) (P:provider G F) v k C t A
 (BH:derives G (Le (helpers F) (box F))) (BD:derives G (Le (data F) (box F))) (BT:derives G (Le (depth F) (box F)))
 (Z:derives G (state F v k C))
 (tables:forall i,4<=i->i<8->derives G (Le (v i) (box F)))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin F) k C t A))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal (origin F) k t)):
 derives G (result F k C t A (v 12) (v 13) (v 14)).
Proof.
 apply (total_normal G F M P v k C t A BH BD BT Z tables TY).
 eapply (ArithmeticRelativeModelCarrier.two_model_fact _ _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal [k;t]);
 [exact (M source_normal)|exact (M source_syntax)|exact (original_model _ _ (M origin_model))|exact (original_model _ _ (M terminal_model))|
 exact (normal_model _ _ (M origin_model))|exact (normal_model _ _ (M terminal_model))|exact NF].
Defined.
End ArithmeticFusedZeroPrefixInitial.
Print Assumptions ArithmeticFusedZeroPrefixInitial.initial.
Print Assumptions ArithmeticFusedZeroPrefixInitial.from_profile.
Print Assumptions ArithmeticFusedZeroPrefixInitial.from_numerical.
Print Assumptions ArithmeticFusedZeroPrefixInitial.total.
Print Assumptions ArithmeticFusedZeroPrefixInitial.total_normal.
