(** A proper subterm can be checked under a different source binder and a
    different target prefix. Quantify over those five frame coordinates
    in the subject induction, keeping the finite observers fixed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerFacts ArithmeticHereditaryNormalSyntax ArithmeticOffsetEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureSupportedPrior ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedFutureFrameInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module R:=ArithmeticFusedFutureSupportedPrior.ArithmeticFusedFutureSupportedPrior.
Local Abbreviation rn:=rename_term.
Definition local P k C n D E:=Parameters (construction P) (maps P) (prefixes P) (source P) (target P) (ceiling P) (width P) k C n D E.
Lemma row_sub P I B t f:subst_formula f (R.row P I B t)=R.row (sub f P) (subst_term f I) (subst_term f B) (subst_term f t).
Proof. unfold R.row,R.contextual,entries,R.leaves,R.shifts;cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticOffsetEnvironmentSyntax.source_scoped_subst,ArithmeticHereditaryNormalSyntax.environment_subst,
 !ArithmeticUniversalBlocks.block_subst,point_sub,R.base_sub,R.world_sub,!lift_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition rows P Z I B t:=alls 5 Z (R.row (local (lift 5 P) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)) (up 5 I) (up 5 B) (up 5 t)).
Definition property P Z I B:=rows (ren Datatypes.S P) (shift_term Z) (shift_term I) (shift_term B) (Var 0).
Definition prior P Z I B t:=before (property P Z I B) t.
Lemma local_action P k C n D E f:action f (local P k C n D E)=local (action f P) (f k) (f C) (f n) (f D) (f E).
Proof. reflexivity. Qed.
Lemma rows_ren P Z I B t f:rename_formula f (rows P Z I B t)=rows (ren f P) (rn f Z) (rn f I) (rn f B) (rn f t).
Proof. unfold rows;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,R.row_ren,!ArithmeticBoundedClauseSyntax.up_rename.
 unfold ren at 1;rewrite local_action. change (action _ (lift 5 P)) with (ren (ArithmeticClauseRenaming.lift_many 5 f) (lift 5 P));rewrite lift_ren;reflexivity. Qed.
Lemma rows_sub P Z I B t f:subst_formula f (rows P Z I B t)=rows (sub f P) (subst_term f Z) (subst_term f I) (subst_term f B) (subst_term f t).
Proof. unfold rows;rewrite ArithmeticUniversalBlocks.block_subst,row_sub,!ArithmeticGroundHornSyntax.lifted_up.
 unfold sub at 1;rewrite local_action. change (action _ (lift 5 P)) with (sub (ArithmeticGroundHornSyntax.lifts 5 f) (lift 5 P));rewrite lift_sub;reflexivity. Qed.
Lemma one_inst P t:sub (replace_zero t) (ren Datatypes.S P)=P.
Proof. unfold sub,ren;rewrite action_compose;transitivity (action (fun x=>x) P);[apply action_ext;intro x;apply instantiate_shift_term|apply identity]. Qed.
Lemma prop_inst P Z I B t:inst t (property P Z I B)=rows P Z I B t.
Proof. unfold inst,property;rewrite rows_sub,one_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren P Z I B f:rename_formula (lift_rename f) (property P Z I B)=property (ren f P) (rn f Z) (rn f I) (rn f B).
Proof. unfold property;rewrite rows_ren,!rename_shift. change (ren (lift_rename f) (ren Datatypes.S P)) with (ren (ArithmeticClauseRenaming.lift_many 1 f) (lift 1 P));rewrite lift_ren;reflexivity. Qed.
Lemma prior_ren P Z I B t f:rename_formula f (prior P Z I B t)=prior (ren f P) (rn f Z) (rn f I) (rn f B) (rn f t).
Proof. unfold prior;rewrite before_rename,prop_ren;reflexivity. Qed.
Definition bound Z k C n D E:=And (Le k Z) (And (Le C Z) (And (Le n Z) (And (Le D Z) (Le E Z)))).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition select G P Z I B t k C n D E (H:derives G (rows P Z I B t)) (D0:derives G (bound Z k C n D E)):derives G (R.row (local P k C n D E) I B t).
Proof. pose (v:=fun j:nat=>match j with 0=>E|1=>D|2=>n|3=>C|_=>k end).
 pose proof (ArithmeticUniversalBlocks.assigned 5 G Z _ v ltac:(intros [|[|[|[|[|j]]]]] LT;cbn [v];try lia;field D0) H) as X.
 rewrite row_sub,!ArithmeticLocalAssignments.assign_up in X;unfold sub at 1 in X;rewrite local_action in X.
 change (action _ (lift 5 P)) with (sub (ArithmeticLocalAssignments.assign 5 v) (lift 5 P)) in X;rewrite assign_params in X;exact X.
Defined.
Definition prior_at G P Z I B t k C n D E (H:derives G (prior P Z I B t)) (D0:derives G (bound Z k C n D E)):derives G (R.prior (local P k C n D E) I B t).
Proof. pose proof (renaming _ _ Datatypes.S H) as PH;rewrite prior_ren in PH. pose proof (renaming _ _ Datatypes.S D0) as PB.
 apply all_intro,imp_intro,imp_intro.
 match goal with |-derives ?J _=>pose proof (ArithmeticPrefixRules.use_row J (property (ren Datatypes.S P) (shift_term Z) (shift_term I) (shift_term B)) (shift_term t) (Var 0) (under _ _ _ (under _ _ _ PH)) (here _ _)) as W end.
 rewrite prop_inst in W;exact (select _ _ _ _ _ _ (shift_term k) (shift_term C) (shift_term n) (shift_term D) (shift_term E) W (under _ _ _ (under _ _ _ PB))).
Defined.
Definition step G P Z I B:=forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f->forall t,derives J (prior (ren f P) (rn f Z) (rn f I) (rn f B) t)->derives J (rows (ren f P) (rn f Z) (rn f I) (rn f B) t).
Theorem all_rows G P Z I B (go:step G P Z I B):derives G (All (property P Z I B)).
Proof. apply ArithmeticStrongInduction.course_of_values;[apply alls_bounded,R.row_bounded|].
 apply all_intro,imp_intro;eapply (go _ Datatypes.S);[intros X D;apply under;exact (renaming _ _ Datatypes.S D)|].
 unfold prior;rewrite <-prop_ren;apply here.
Qed.
End ArithmeticFusedFutureFrameInduction.
Print Assumptions ArithmeticFusedFutureFrameInduction.prior_at.
Print Assumptions ArithmeticFusedFutureFrameInduction.all_rows.
