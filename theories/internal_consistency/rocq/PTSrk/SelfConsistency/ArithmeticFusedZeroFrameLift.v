(** The thirteen bounded witnesses of a child frame: twelve worker and
    budget fields and one actual environment shift. The scope and contexts
    are fixed by the binder, so all structural siblings share them. *)
From Stdlib Require Import Lists.List Arith.Compare_dec Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBoundedWorkerLimitActions ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticLiftedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticSupportedLiftInstances ArithmeticJointFrameSyntax ArithmeticJointWorkerData
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameAdvance
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroTypedApplication ArithmeticSupportedEnvironmentSyntax.
Module ArithmeticFusedZeroFrameLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions.ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Definition child (z:nat->term) n D X j:=match j with 12=>Succ n|13=>binary GExtend D X|14=>ArithmeticLiftedEnvironmentSyntax.lifted (z 12)|_=>z j end.
Definition at_child F z k C A n D E X:=And (state F (child z n D X) (Succ k) (binary GExtend C A))
 (ArithmeticSupportedLiftResult.shifted (terminal F) E (z 12)).
Definition lifted F k C A n D E X:=ArithmeticBoundedQuantifierBlocks.exists_block 13 (box F)
 (at_child (up_family 13 F) Var (up 13 k) (up 13 C) (up 13 A) (up 13 n) (up 13 D) (up 13 E) (up 13 X)).
Lemma state_ext F v w k C (H:forall i,i<15->v i=w i):state F v k C=state F w k C.
Proof. unfold state,worker;do 15 (rewrite H by lia);reflexivity. Qed.
Lemma at_ext F v w k C A n D E X (H:forall i,i<13->v i=w i):at_child F v k C A n D E X=at_child F w k C A n D E X.
Proof. unfold at_child;rewrite (H 12 ltac:(lia));f_equal;apply state_ext.
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]] Hi;try lia;unfold child;rewrite ?H by lia;reflexivity. Qed.
Lemma at_rename F v k C A n D E X f:rename_formula f (at_child F v k C A n D E X)=at_child (rename_family f F)
 (fun i=>rename_term f (v i)) (rename_term f k) (rename_term f C) (rename_term f A) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f X).
Proof. unfold at_child;cbn [rename_formula];rewrite state_ren,ArithmeticSupportedLiftResult.shifted_rename,ArithmeticBinaryConstructors.binary_rename.
 f_equal;apply state_ext;intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]] Hi;try lia;
 cbn [child];first [reflexivity|apply ArithmeticBinaryConstructors.binary_rename|apply ArithmeticLiftedEnvironmentSyntax.lifted_rename]. Qed.
Lemma at_sub F v k C A n D E X f:subst_formula f (at_child F v k C A n D E X)=at_child (subst_family f F)
 (fun i=>subst_term f (v i)) (subst_term f k) (subst_term f C) (subst_term f A) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f X).
Proof. unfold at_child;cbn [subst_formula];rewrite state_subst,ArithmeticSupportedLiftResult.shifted_subst,ArithmeticBoundedWorkerLimitActions.binary_subst.
 f_equal;apply state_ext;intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]] Hi;try lia;
 cbn [child];first [reflexivity|apply ArithmeticBoundedWorkerLimitActions.binary_subst|apply ArithmeticLiftedEnvironmentSyntax.lifted_subst]. Qed.
Lemma lifted_rename F k C A n D E X f:rename_formula f (lifted F k C A n D E X)=lifted (rename_family f F)
 (rename_term f k) (rename_term f C) (rename_term f A) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f X).
Proof. unfold lifted;rewrite ArithmeticBoundedClauseSyntax.block_rename,at_rename,up_ren,!up_rename;reflexivity. Qed.
Definition pack G F z k C A n D E X (B:forall i,i<13->derives G (Le (z i) (box F))) (H:derives G (at_child F z k C A n D E X)):
 derives G (lifted F k C A n D E X).
Proof. unfold lifted;eapply (ArithmeticWitnessAssignments.witnesses G 13 _ _ z);[exact B|].
 rewrite at_sub,family_assign,!assign_up;replace (at_child F _ k C A n D E X) with (at_child F z k C A n D E X);[exact H|].
 apply at_ext;intros i Hi;symmetry;cbn [subst_term];apply assign_before,Hi. Defined.
Definition under G F z k C A n D E X t T (B:forall i,i<13->derives G (Le (z i) (box F))) (H:derives G (at_child F z k C A n D E X))
 (cap:derives G (Le (data F) (box F))) (N:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) (Succ k) t))
 (IH:derives G (spec F (Succ k) (binary GExtend C A) t T)):
 derives G (result F (Succ k) (binary GExtend C A) t T (Succ n) (binary GExtend D X) (ArithmeticLiftedEnvironmentSyntax.lifted (z 12))).
Proof.
 pose (u:=child z n D X). pose proof (and_left _ _ _ H) as state0.
 eapply (use G F u (Succ k) (binary GExtend C A) t T);[|exact IH|exact state0|exact N].
 intros i Hi;destruct (lt_dec i 12) as [J|J].
 - replace (u i) with (z i);[apply B;lia|]. destruct i as [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]];try lia;reflexivity.
 - assert (BW:derives G (Le (worker_bound (worker u)) (data F))) by (exact (local_worker G F u _ _ state0)).
   destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]];try lia;refine (transitive _ _ _ _ _ cap).
   + exact (target_scope_bound _ _ u _ _ state0).
   + exact (target_context_bound _ _ u _ _ state0).
   + eapply transitive;[|exact BW];apply ArithmeticDiscreteOrder.reflects.
     exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope)
     [u 12;Succ k;u 14] 2 (and_left _ _ _ (environment _ _ u _ _ state0))).
Defined.
Definition from_step G F v k C A X Y a av AX Rk Nk Tk Ek
 (M:ready G F) (P:derives G (state F v k C))
 (H:derives G (ArithmeticJointFrameSyntax.point (base F) (logarithm F) (depth F) (v 8) (origin F) (source_prefix F) (target_prefix F)
 (worker v) (v 9) (v 10) Zero (source_scope F) (source_context F) (target_scope F) (target_context F) (v 8) k C (v 12) (v 13) A X (v 14) Rk Nk Tk Ek))
 (L:derives G (ArithmeticSupportedLiftResult.point (origin F) (source_prefix F) (target_prefix F)
 (ArithmeticFusedZeroFrameAdvance.successor_model v (fun j=>match j with 0=>Rk|1=>Nk|2=>Tk|_=>Ek end))
 (ArithmeticJointWorkerData.next_data (worker v) (v 9) (v 10)) Zero (source_scope F) (source_context F) (target_scope F) (target_context F)
 (v 8) k C (v 12) (v 13) A X (v 14) Y))
 (D:derives G (ArithmeticFusedZeroTypedApplication.point (classes F) (terminal F) (destination F) Zero
 k C (v 12) (v 13) (v 14) A (unary TSort a) X AX)) (N:derives G (ArithmeticFusedZeroTypedApplication.grade (destination F) a av))
 (R:derives G (Le (ArithmeticFusedZeroFrameAdvance.wflimit F) (normal_bound (destination F))))
 (BH:derives G (Le (helpers F) (box F))) (BD:derives G (Le (data F) (box F))) (BI:derives G (Le (depth F) (box F)))
 (TB:forall j,j<4->derives G (Le (match j with 0=>Rk|1=>Nk|2=>Tk|_=>Ek end) (box F))):
 derives G (lifted F k C A (v 12) (v 13) (v 14) X).
Proof.
 pose (q:=fun j:nat=>match j with 0=>Rk|1=>Nk|2=>Tk|_=>Ek end).
 pose (u:=ArithmeticFusedZeroFrameAdvance.next v q X Y).
 pose (z:=fun i=>match i with 12=>Y|_=>u i end).
 pose proof (ArithmeticFusedZeroFrameAdvance.child_state G F v k C A X Y a av AX Rk Nk Tk Ek M P H L D N R) as K.
 pose proof (ArithmeticFusedZeroFrameAdvance.shift_terminal G F v k C A X Y a av AX Rk Nk Tk Ek M P H L D N R) as S.
 pose proof (ArithmeticFusedZeroFrameAdvance.fields G F v k C A X Y Rk Nk Tk Ek H L BH BD BI TB) as B.
 eapply (pack G F z);[|apply and_intro;[exact K|exact S]].
 intros i Hi;destruct (lt_dec i 12) as [J|J].
 - replace (z i) with (u i);[exact (B i ltac:(lia))|]. destruct i as [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]];try lia;reflexivity.
 - assert (i=12) by lia;subst i;change (derives G (Le Y (box F))).
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift)
   [v 14;Y] 1 (and_left _ _ _ L))|exact (B 2 ltac:(lia))].
Defined.
End ArithmeticFusedZeroFrameLift.
Print Assumptions ArithmeticFusedZeroFrameLift.under.
Print Assumptions ArithmeticFusedZeroFrameLift.from_step.
