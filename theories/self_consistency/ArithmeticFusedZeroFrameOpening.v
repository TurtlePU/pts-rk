(** Eliminate the two bounded allocations of a genuine binder package.
    Only the chosen supported child frame and its actual shift are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticTypingOffsetParameters
 ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticSupportedLiftInstances ArithmeticSupportedLiftModelResult ArithmeticSupportedLiftActions
 ArithmeticJointFrameSyntax ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameInduction ArithmeticFusedZeroFrameAdvance
 ArithmeticFusedZeroFrameLift ArithmeticFusedZeroTypedApplication ArithmeticNormalizedProgram ArithmeticCallSyntax.
Module ArithmeticFusedZeroFrameOpening.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions.ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Definition raw_point F v k C A X Rk Nk Tk Ek:=ArithmeticJointFrameSyntax.point (base F) (logarithm F) (depth F) (v 8) (origin F)
 (source_prefix F) (target_prefix F) (worker v) (v 9) (v 10) Zero (source_scope F) (source_context F) (target_scope F) (target_context F)
 (v 8) k C (v 12) (v 13) A X (v 14) Rk Nk Tk Ek.
Definition package F v k C A X B:=ArithmeticJointFrameSyntax.package B (base F) (logarithm F) (depth F) (v 8) (origin F)
 (source_prefix F) (target_prefix F) (worker v) (v 9) (v 10) Zero (source_scope F) (source_context F) (target_scope F) (target_context F)
 (v 8) k C (v 12) (v 13) A X (v 14).
Definition declaration F v k C A a X AX:=ArithmeticFusedZeroTypedApplication.point (classes F) (terminal F) (destination F) Zero
 k C (v 12) (v 13) (v 14) A (unary TSort a) X AX.
Lemma declaration_ren F v k C A a X AX f:rename_formula f (declaration F v k C A a X AX)=
 declaration (rename_family f F) (fun i=>rename_term f (v i)) (rename_term f k) (rename_term f C) (rename_term f A) (rename_term f a) (rename_term f X) (rename_term f AX).
Proof. unfold declaration,ArithmeticFusedZeroTypedApplication.point;rewrite ArithmeticTypedReplacementSyntax.point_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma point_ren F v k C A X Rk Nk Tk Ek f:rename_formula f (raw_point F v k C A X Rk Nk Tk Ek)=raw_point (rename_family f F)
 (fun i=>rename_term f (v i)) (rename_term f k) (rename_term f C) (rename_term f A) (rename_term f X)
 (rename_term f Rk) (rename_term f Nk) (rename_term f Tk) (rename_term f Ek).
Proof. unfold raw_point,ArithmeticJointFrameSyntax.point;cbn [rename_formula];rewrite ArithmeticJointFrameSyntax.frame_rename,
 ArithmeticSupportedLiftModelResult.point_rename,ArithmeticSupportedLiftActions.output_rename,ArithmeticJointWorkerData.logarithm_rename,
 ArithmeticJointWorkerDataGuards.next_data_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma wf_ren F f:rename_term f (ArithmeticFusedZeroFrameAdvance.wflimit F)=ArithmeticFusedZeroFrameAdvance.wflimit (rename_family f F).
Proof. unfold ArithmeticFusedZeroFrameAdvance.wflimit,ArithmeticNormalizedProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map];
 rewrite data_rename;reflexivity. Qed.
Local Ltac use_ready H:=let r:=fresh "requirement" in intro r;let X:=fresh "fixed" in pose proof (H r) as X;apply under;exact X.
Local Ltac normalise V:=repeat first [rewrite point_ren in V|rewrite state_ren in V|rewrite declaration_ren in V|
 rewrite wf_ren in V|rewrite data_rename in V|rewrite helpers_rename in V|rewrite fact_rename in V|
 progress cbn [rename_formula rename_term map] in V].
Local Ltac lift_one G H:=let V:=fresh "moved" in pose proof (renaming G _ Datatypes.S H) as V;
 unfold ArithmeticFusedZeroTypedApplication.grade in V;normalise V;apply under;exact V.
Local Ltac four G B H:=let V:=fresh "moved" in pose proof (push 4 B G _ H) as V;
 unfold raise,ArithmeticFusedZeroTypedApplication.grade in V;normalise V;apply under;exact V.
Section Opening.
Variables (G:list formula) (F:family) (v:nat->term) (k C A X AX a av:term).
Hypothesis M:ready G F.
Hypothesis P:derives G (state F v k C).
Hypothesis D:derives G (declaration F v k C A a X AX).
Hypothesis N:derives G (ArithmeticFusedZeroTypedApplication.grade (destination F) a av).
Hypothesis W:derives G (Le (ArithmeticFusedZeroFrameAdvance.wflimit F) (normal_bound (destination F))).
Hypothesis BH:derives G (Le (helpers F) (box F)).
Hypothesis BD:derives G (Le (data F) (box F)).
Hypothesis BI:derives G (Le (depth F) (box F)).
Definition after_tables Rk Nk Tk Ek (H:derives G (raw_point F v k C A X Rk Nk Tk Ek))
 (T:forall i,i<4->derives G (Le (match i with 0=>Rk|1=>Nk|2=>Tk|_=>Ek end) (box F))):
 derives G (ArithmeticFusedZeroFrameLift.lifted F k C A (v 12) (v 13) (v 14) X).
Proof.
 pose proof (ArithmeticFusedZeroFrameInduction.renamed _ F Datatypes.S M) as PM.
 eapply ex_elim;[eapply and_right;eapply and_right;exact H|].
 unfold shift_formula;rewrite ArithmeticFusedZeroFrameLift.lifted_rename.
 eapply (ArithmeticFusedZeroFrameLift.from_step _ (rename_family Datatypes.S F) (fun i=>shift_term (v i))
 (shift_term k) (shift_term C) (shift_term A) (shift_term X) (Var 0) (shift_term a) (shift_term av) (shift_term AX)
 (shift_term Rk) (shift_term Nk) (shift_term Tk) (shift_term Ek)).
 - use_ready PM.
 - lift_one G P.
 - lift_one G H.
 - match goal with |-derives (?Z::?K) _=>pose proof (and_right _ _ _ (here K Z)) as Y end.
   match type of Y with derives _ ?left=>match goal with |-derives ?K ?right=>refine (eq_rect left (derives K) Y right _) end end.
   unfold shift_term;rewrite ArithmeticSupportedLiftActions.output_rename,ArithmeticJointWorkerDataGuards.next_data_rename;reflexivity.
 - lift_one G D.
 - lift_one G N.
 - lift_one G W.
 - lift_one G BH.
 - lift_one G BD.
 - lift_one G BI.
 - intros [|[|[|[|i]]]] Hi;try lia;first [lift_one G (T 0 ltac:(lia))|lift_one G (T 1 ltac:(lia))|lift_one G (T 2 ltac:(lia))|lift_one G (T 3 ltac:(lia))].
Defined.
End Opening.
Section Enter.
Variables (G:list formula) (F:family) (v:nat->term) (k C A X AX a av:term).
Hypothesis M:ready G F.
Hypothesis P:derives G (state F v k C).
Hypothesis D:derives G (declaration F v k C A a X AX).
Hypothesis N:derives G (ArithmeticFusedZeroTypedApplication.grade (destination F) a av).
Hypothesis W:derives G (Le (ArithmeticFusedZeroFrameAdvance.wflimit F) (normal_bound (destination F))).
Hypothesis BH:derives G (Le (helpers F) (box F)).
Hypothesis BD:derives G (Le (data F) (box F)).
Hypothesis BI:derives G (Le (depth F) (box F)).
Definition open B (H:derives G (package F v k C A X B)) (cap:derives G (Le B (box F))):
 derives G (ArithmeticFusedZeroFrameLift.lifted F k C A (v 12) (v 13) (v 14) X).
Proof.
 pose proof (ArithmeticFusedZeroFrameInduction.pushed 4 B G F M) as PM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite ArithmeticFusedZeroFrameLift.lifted_rename.
 refine (after_tables _ (up_family 4 F) (fun i=>up 4 (v i)) (up 4 k) (up 4 C) (up 4 A) (up 4 X) (up 4 AX) (up 4 a) (up 4 av)
 _ _ _ _ _ _ _ _ (Var 3) (Var 2) (Var 1) (Var 0) _ _).
 - use_ready PM.
 - four G B P.
 - four G B D.
 - four G B N.
 - four G B W.
 - four G B BH.
 - four G B BD.
 - four G B BI.
 - apply here.
 - intros [|[|[|[|i]]]] Hi;try lia;(eapply transitive;[apply under;apply (ArithmeticClauseAssignments.variable_bound 4 B G);lia|four G B cap]).
Defined.
End Enter.
End ArithmeticFusedZeroFrameOpening.
Print Assumptions ArithmeticFusedZeroFrameOpening.open.
