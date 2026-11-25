(** Simultaneous course-of-values induction at all local contexts and all
    shorter remaining horizons. Rows observe offsets and typed prefixes;
    they are independent of the insertion graph later chosen to certify
    that horizon. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetReamount ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureSupportedPrior ArithmeticFusedFutureFrameInduction ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedFutureHorizonInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module A:=ArithmeticTypingOffsetReamount.ArithmeticTypingOffsetReamount.
Module C:=ArithmeticFusedFutureFrameInduction.ArithmeticFusedFutureFrameInduction.
Module R:=ArithmeticFusedFutureSupportedPrior.ArithmeticFusedFutureSupportedPrior.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Definition horizon P h j:=Parameters (construction P) (maps P) (A.at_amount (prefixes P) h j) (source P) (target P) (ceiling P) (width P)
 (arity P) (domain P) (depth P) (context P) (env P).
Lemma ren_horizon P h j f:ren f (horizon P h j)=horizon (ren f P) (rn f h) (rn f j).
Proof. destruct P as [w l q];destruct q;reflexivity. Qed.
Lemma sub_horizon P h j f:sub f (horizon P h j)=horizon (sub f P) (st f h) (st f j).
Proof. destruct P as [w l q];destruct q;reflexivity. Qed.
Definition rows P Z I B h t:=BAll h (C.rows (horizon (ren Datatypes.S P) (Var 0) Zero)
 (shift_term Z) (shift_term I) (shift_term B) (shift_term t)).
Definition property P Z I B h:=rows (ren Datatypes.S P) (shift_term Z) (shift_term I) (shift_term B) (shift_term h) (Var 0).
Definition prior P Z I B h t:=before (property P Z I B h) t.
Lemma rows_ren P Z I B h t f:rename_formula f (rows P Z I B h t)=rows (ren f P) (rn f Z) (rn f I) (rn f B) (rn f h) (rn f t).
Proof. unfold rows,BAll;cbn [rename_formula rename_term];rewrite C.rows_ren,ren_horizon,!rename_shift.
 change (ren (lift_rename f) (ren Datatypes.S P)) with (ren (ArithmeticClauseRenaming.lift_many 1 f) (lift 1 P));rewrite lift_ren;reflexivity. Qed.
Lemma rows_sub P Z I B h t f:subst_formula f (rows P Z I B h t)=rows (sub f P) (st f Z) (st f I) (st f B) (st f h) (st f t).
Proof. unfold rows,BAll;cbn [subst_formula subst_term];rewrite C.rows_sub,sub_horizon,!ArithmeticDigitSubstitution.lift_shift.
 change (sub (lift_subst f) (ren Datatypes.S P)) with (sub (ArithmeticGroundHornSyntax.lifts 1 f) (lift 1 P));rewrite lift_sub;reflexivity. Qed.
Lemma prop_inst P Z I B h t:inst t (property P Z I B h)=rows P Z I B h t.
Proof. unfold inst,property;rewrite rows_sub,C.one_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren P Z I B h f:rename_formula (lift_rename f) (property P Z I B h)=property (ren f P) (rn f Z) (rn f I) (rn f B) (rn f h).
Proof. unfold property;rewrite rows_ren,!rename_shift. change (ren (lift_rename f) (ren Datatypes.S P)) with (ren (ArithmeticClauseRenaming.lift_many 1 f) (lift 1 P));rewrite lift_ren;reflexivity. Qed.
Lemma prior_ren P Z I B h t f:rename_formula f (prior P Z I B h t)=prior (ren f P) (rn f Z) (rn f I) (rn f B) (rn f h) (rn f t).
Proof. unfold prior;rewrite before_rename,prop_ren;reflexivity. Qed.
Definition at_horizon G P Z I B h e j t (H:derives G (rows P Z I B h t)) (E:derives G (Le e h)):derives G (C.rows (horizon P e j) Z I B t).
Proof. pose proof (all_elim _ _ e H) as V;unfold inst in V;cbn [subst_formula subst_term replace_zero] in V;rewrite C.rows_sub,sub_horizon,C.one_inst,!instantiate_shift_term in V.
 exact (imp_elim _ _ _ V E). Defined.
Definition prior_at G P Z I B h e j t k D n X env0 (H:derives G (prior P Z I B h t)) (E:derives G (Le e h)) (V:derives G (C.bound Z k D n X env0)):
 derives G (R.prior (C.local (horizon P e j) k D n X env0) I B t).
Proof. pose proof (renaming _ _ Datatypes.S H) as HH;rewrite prior_ren in HH. pose proof (renaming _ _ Datatypes.S E) as EF.
 pose proof (renaming _ _ Datatypes.S V) as VV. unfold C.bound in VV;cbn [rename_formula] in VV.
 apply all_intro,imp_intro,imp_intro.
 match goal with |-derives ?J _=>pose proof (ArithmeticPrefixRules.use_row J (property (ren Datatypes.S P) (shift_term Z) (shift_term I) (shift_term B) (shift_term h))
 (shift_term t) (Var 0) (under _ _ _ (under _ _ _ HH)) (here _ _)) as W end.
 rewrite prop_inst in W.
 pose proof (at_horizon _ _ _ _ _ _ (shift_term e) (shift_term j) _ W (under _ _ _ (under _ _ _ EF))) as Hh.
 pose proof (C.select _ _ _ _ _ _ (shift_term k) (shift_term D) (shift_term n) (shift_term X) (shift_term env0) Hh (under _ _ _ (under _ _ _ VV))) as out.
 unfold R.property. unfold ren at 1;rewrite C.local_action.
 change (action (rn Datatypes.S) (horizon P e j)) with (ren Datatypes.S (horizon P e j));rewrite ren_horizon;exact out.
Defined.
Definition step G P Z I B h:=forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f->forall t,derives J (prior (ren f P) (rn f Z) (rn f I) (rn f B) (rn f h) t)->
 derives J (rows (ren f P) (rn f Z) (rn f I) (rn f B) (rn f h) t).
Theorem all_rows G P Z I B h (go:step G P Z I B h):derives G (All (property P Z I B h)).
Proof. apply ArithmeticStrongInduction.course_of_values;[apply bounded_all,ArithmeticBoundedQuantifierBlocks.alls_bounded,R.row_bounded|].
 apply all_intro,imp_intro;eapply (go _ Datatypes.S);[intros X D;apply under;exact (renaming _ _ Datatypes.S D)|].
 unfold prior;rewrite <-prop_ren;apply here.
Qed.
End ArithmeticFusedFutureHorizonInduction.
Print Assumptions ArithmeticFusedFutureHorizonInduction.at_horizon.
Print Assumptions ArithmeticFusedFutureHorizonInduction.prior_at.
Print Assumptions ArithmeticFusedFutureHorizonInduction.all_rows.
