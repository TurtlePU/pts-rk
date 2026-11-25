(** A weak-head contraction has either already fired or survives with
    exactly its original certificate in the common finite observer. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFusedSymbolicHeadStore ArithmeticWorkerBodyParallelProgram ArithmeticWeakTargetModelRecovery ArithmeticNormalizedFacts ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks ArithmeticProjectedRawInput.
Module ArithmeticFusedSymbolicHeadResidual.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.
Local Abbreviation rn:=rename_term. Local Abbreviation sub:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation step:=ArithmeticFusedSymbolicHeadStore.step. Local Abbreviation action:=ArithmeticFusedSymbolicHeadStore.action.
Local Abbreviation ren:=ArithmeticFusedSymbolicHeadStore.ren.
Definition act f (p:nat->term) i:=sub f (p i).
Definition pair p n c u x y:=And (action p n x c y)(step p n u y).
Definition result p n c u x:=Or (step p n u x)(BEx (p 0)(pair (ren S p)(shift_term n)(shift_term c)(shift_term u)(shift_term x)(Var 0))).
Lemma pair_ren p n c u x y f:rename_formula f (pair p n c u x y)=pair (ren f p)(rn f n)(rn f c)(rn f u)(rn f x)(rn f y).
Proof. unfold pair,step,action;cbn [rename_formula];rewrite ArithmeticWeakTargetModelRecovery.weak_rename,ArithmeticWorkerBodyParallelProgram.pass_rename;reflexivity. Qed.
Lemma pair_sub p n c u x y f:subst_formula f (pair p n c u x y)=pair (act f p)(sub f n)(sub f c)(sub f u)(sub f x)(sub f y).
Proof. unfold pair,step,action;cbn [subst_formula];rewrite ArithmeticWeakTargetModelRecovery.weak_subst,ArithmeticWorkerBodyParallelProgram.pass_subst;reflexivity. Qed.
Lemma result_ren p n c u x f:rename_formula f (result p n c u x)=result (ren f p)(rn f n)(rn f c)(rn f u)(rn f x).
Proof. unfold result,step,BEx;cbn [rename_formula];rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,pair_ren.
 unfold pair,step,action,ArithmeticWeakTargetModelRecovery.weak,ren;cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma result_sub p n c u x f:subst_formula f (result p n c u x)=result (act f p)(sub f n)(sub f c)(sub f u)(sub f x).
Proof. unfold result,step,BEx;cbn [subst_formula];rewrite ArithmeticWorkerBodyParallelProgram.pass_subst,pair_sub.
 unfold pair,step,action,ArithmeticWeakTargetModelRecovery.weak,ren,act;cbn [subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma bounded_result p n c u x:bounded (result p n c u x).
Proof. unfold result,pair,step,action,ArithmeticWeakTargetModelRecovery.weak;apply bounded_or;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_ex,bounded_and;[apply ArithmeticNormalizedFacts.fact_bounded|apply ArithmeticCheckerFacts.fact_bounded]]. Qed.
Definition skip G p n c u x (D:derives G (step p n u x)):derives G (result p n c u x):=or_left _ _ _ D.
Definition take G p n c u x y (w:derives G (action p n x c y))(e:derives G (step p n u y)):derives G (result p n c u x).
Proof.
 apply or_right,(ex_intro _ _ y);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite pair_sub,!instantiate_shift_term.
 apply and_intro;[exact (ArithmeticFusedSymbolicHeadStore.field_bound _ _ _ _ _ e)|].
 unfold pair,step,action,ArithmeticWeakTargetModelRecovery.weak,act,ren;repeat rewrite instantiate_shift_term;apply and_intro;assumption.
Defined.
Definition cases G p n c u x Z (H:derives G (result p n c u x))
 (left:forall J f,ext G J f->derives J (step (ren f p)(rn f n)(rn f u)(rn f x))->derives J (rename_formula f Z))
 (right:forall J f y,ext G J f->derives J (action (ren f p)(rn f n)(rn f x)(rn f c)y)->derives J (step (ren f p)(rn f n)(rn f u)y)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply or_elim;[exact H| |].
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z);eapply (left _ (fun i=>i));[intros t h;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact h|].
   unfold step,ren;rewrite !ArithmeticClauseRenaming.term_identity;apply here.
 - eapply ex_elim;[apply here|];match goal with |-derives (?F::?K) _=>pose (r:=and_right _ _ _ (here K F)) end.
   eapply (right _ S (Var 0));[intros t h;apply under,renaming,under;exact h|eapply and_left;exact r|eapply and_right;exact r].
Defined.
End ArithmeticFusedSymbolicHeadResidual.
Print Assumptions ArithmeticFusedSymbolicHeadResidual.cases.
