(** The same-rank structural induction hypothesis at a strictly smaller
    subject. All other arguments of the original worker row remain arbitrary,
    including the target context and the simultaneous environment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax
 ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticTypedReplacementSyntax ArithmeticFusedWorkerRow.
Module ArithmeticFusedFutureProperChild.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation pt:=ArithmeticFusedWorkerRow.point.
Local Abbreviation data:=ArithmeticFusedWorkerRow.data.
Local Abbreviation room:=ArithmeticFusedWorkerRow.room.
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation radius:=ArithmeticFusedWorkerRow.radius.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation env:=ArithmeticJointEnvironment.environment.
Local Abbreviation res:=ArithmeticTypedReplacementSyntax.result.
Definition row O J I B r t:=alls 7 (radius O J I) (pt (up_parameters 7 O) (up_parameters 7 J) (up 7 I) (up 7 B) (up 7 r)
 (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (up 7 t) (Var 5) (Var 6)).
Definition property O J I B r:=row (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S J) (shift_term I) (shift_term B) (shift_term r) (Var 0).
Definition prior O J I B r parent:=ArithmeticInductionSyntax.before (property O J I B r) parent.
Lemma row_ren O J I B r t f:rename_formula f (row O J I B r t)=row (rename_parameters f O) (rename_parameters f J) (rename_term f I) (rename_term f B) (rename_term f r) (rename_term f t).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,ArithmeticFusedWorkerRow.point_rename,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_sub O J I B r t f:subst_formula f (row O J I B r t)=row (subst_parameters f O) (subst_parameters f J) (subst_term f I) (subst_term f B) (subst_term f r) (subst_term f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,ArithmeticFusedWorkerRow.point_subst,!up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_bound O J I B r t:bounded (row O J I B r t).
Proof. apply alls_bounded,ArithmeticFusedWorkerRow.point_bounded. Qed.
Lemma prior_ren O J I B r parent f:rename_formula f (prior O J I B r parent)=prior (rename_parameters f O) (rename_parameters f J) (rename_term f I) (rename_term f B) (rename_term f r) (rename_term f parent).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename;unfold property;rewrite row_ren,!parameters_shift,!rename_shift;reflexivity. Qed.
Lemma property_inst O J I B r t:inst t (property O J I B r)=row O J I B r t.
Proof. unfold inst,property;rewrite row_sub,!parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Definition result_at G O J I B r k C n D E t A L parent (P:derives G (prior O J I B r parent)) (LT:derives G (Le (Succ t) parent))
 (BD:derives G (data I t A L)) (HR:derives G (room J B r n D E t A)) (TY:derives G (typing O k C t A)) (NO:derives G (normal O k t)) (WF:derives G (wf J n D)) (HE:derives G (env O J J L r k C n D E)):
 derives G (res O J B (worker_bound J) (worker_table J) r k C n D E t A).
Proof. pose proof (ArithmeticPrefixRules.use_row _ _ _ _ P LT) as H;rewrite property_inst in H.
 pose (v:=fun i=>nth i [k;C;n;D;E;A;L] Zero).
 assert (s:forall i,derives G (Le (nth i [k;C;t;A] Zero) (radius O J I))) by
 (intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [k;C;t;A] i TY)|apply ArithmeticAdditionCancellation.extend_right]).
 assert (w:forall i,derives G (Le (nth i [n;D] Zero) (radius O J I))) by
 (intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D] i WF)|unfold radius;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]).
 assert (e:derives G (Le E (radius O J I))) by
 (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;k;E] 2 (and_left _ _ _ HE))|unfold radius;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;apply ArithmeticDigitBounds.extend_left]]).
 assert (l:derives G (Le L (radius O J I))) by (eapply transitive;[exact (and_left _ _ _ BD)|unfold radius;do 2 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|]);apply ArithmeticDigitBounds.extend_left]).
 assert (V:forall i,i<7->derives G (Le (v i) (radius O J I))) by (intros [|[|[|[|[|[|[|i]]]]]]] Hi;try lia;first [exact (s 0)|exact (s 1)|exact (w 0)|exact (w 1)|exact e|exact (s 3)|exact l]).
 pose proof (ArithmeticUniversalBlocks.assigned 7 G _ _ _ V H) as X;rewrite ArithmeticFusedWorkerRow.point_subst,!parameters_assign,!ArithmeticLocalAssignments.assign_up in X.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ X BD) HR) TY) NO) WF) HE).
Defined.
Definition select G O J I B r k C n D E t A L parent (P:derives G (prior O J I B r parent)) (LT:derives G (Le (Succ t) parent)):
 derives G (pt O J I B r k C n D E t A L).
Proof. do 6 apply imp_intro;eapply result_at;[do 6 apply under;exact P|do 6 apply under;exact LT|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Defined.
End ArithmeticFusedFutureProperChild.
Print Assumptions ArithmeticFusedFutureProperChild.select.
