(** Capture the SAME original lambda/classifier witnesses recovered from a
    computed variable. The identity models, environment and both zero-rank
    replacements are constructed, rather than assumed by the capture rule. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticBoundedBlockMapping ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetReamount ArithmeticTypedOffsetPrefix
 ArithmeticRetainedSourceOrigin ArithmeticRetainedSourceClassifier ArithmeticFusedClosureStart ArithmeticOffsetIdentityBudget
 ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureObserverChoice
 ArithmeticFusedFutureBinderActions ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedClosureCapture.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation wr:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation reamount:=ArithmeticTypingOffsetReamount.at_amount.
Local Abbreviation price:=ArithmeticOffsetIdentityBudget.reserve.
Definition head O P n C d u V t T:=ArithmeticRetainedSourceClassifier.point O (reamount P d Zero) n C u V t T.
Definition point O S P W m n C d D u V t T:=And (head O P n C d u V t T)
 (ArithmeticFusedClosureStart.result O S P W m n C t T d D u V).
Definition result O S P W m n C d D u V:=exists_block 2 (normal_bound O)
 (point (up_parameters 2 O) (ArithmeticTypingOffsetParameters.up_parameters 2 S)
 (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticWorkerConstructionSetup.up_parameters 2 W)
 (up 2 m) (up 2 n) (up 2 C) (up 2 d) (up 2 D) (up 2 u) (up 2 V) (Var 1) (Var 0)).
Lemma head_ren O P n C d u V t T f:rename_formula f (head O P n C d u V t T)=
 head (rename_parameters f O) (pr f P) (rn f n) (rn f C) (rn f d) (rn f u) (rn f V) (rn f t) (rn f T).
Proof. unfold head;rewrite ArithmeticRetainedSourceClassifier.point_ren,ArithmeticTypingOffsetReamount.at_amount_rename;reflexivity. Qed.
Lemma point_ren O S P W m n C d D u V t T f:rename_formula f (point O S P W m n C d D u V t T)=
 point (rename_parameters f O) (pr f S) (pr f P) (wr f W)
 (rn f m) (rn f n) (rn f C) (rn f d) (rn f D) (rn f u) (rn f V) (rn f t) (rn f T).
Proof. unfold point;cbn [rename_formula];rewrite head_ren,ArithmeticFusedClosureStart.result_ren;reflexivity. Qed.
Lemma result_ren O S P W m n C d D u V f:rename_formula f (result O S P W m n C d D u V)=
 result (rename_parameters f O) (pr f S) (pr f P) (wr f W)
 (rn f m) (rn f n) (rn f C) (rn f d) (rn f D) (rn f u) (rn f V).
Proof. unfold result;rewrite block_rename,point_ren,up_parameters_rename,
 !ArithmeticTypingOffsetParameters.up_parameters_rename,ArithmeticWorkerConstructionSetup.up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma head_bounded O P n C d u V t T:bounded (head O P n C d u V t T).
Proof. unfold head,ArithmeticRetainedSourceClassifier.point;apply bounded_and;
 [apply ArithmeticRetainedSourceOrigin.point_bounded|apply bounded_and;
 [apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply ArithmeticCheckerFacts.fact_bounded]]. Qed.
Lemma result_bounded O S P W m n C d D u V:bounded (result O S P W m n C d D u V).
Proof. apply exists_bounded,bounded_and;[apply head_bounded|apply ArithmeticFusedClosureStart.result_bounded]. Qed.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition funded G O U W L P J S w credit h n C d D u V
 (MO:derives G (conditions O)) (F:derives G (ArithmeticFusedFutureCompactChoice.funded L W w h))
 (CH:derives G (ArithmeticFusedFutureObserverChoice.chosen U W P J w (ArithmeticFusedFutureMapChoice.visible w h) credit h))
 (PA:derives G (Le (price O) w)) (BD:derives G (Le d h))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D))
 (H:derives G (ArithmeticRetainedSourceClassifier.at_depth O P n C d u V)):
 derives G (result O S P W (ArithmeticFusedFutureMapChoice.visible w h) n C d D u V).
Proof.
 unfold result,ArithmeticRetainedSourceClassifier.at_depth,ArithmeticRetainedSourceClassifier.entry in *.
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact H].
 match goal with |-derives (?A::?K) _=>pose (g:=fun i=>2+i);
 pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 (normal_bound O) G A);
 pose proof (here K A) as old end.
 apply and_intro;[apply here|].
 pose proof (mv _ MO) as OM;rewrite conditions_rename in OM.
 pose proof (mv _ F) as FF;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in FF.
 pose proof (mv _ CH) as HH;rewrite ArithmeticFusedFutureBinderActions.obs_ren,ArithmeticFusedFutureMapChoice.visible_ren in HH.
 pose proof (mv _ PA) as PP;cbn [rename_formula] in PP;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in PP.
 pose proof (mv _ PF) as PC;rewrite ArithmeticTypedOffsetPrefix.state_rename in PC.
 pose proof (and_left _ _ _ old) as source.
 unfold up;rewrite ArithmeticFusedFutureMapChoice.visible_ren.
 eapply (ArithmeticFusedClosureStart.funded _ (rename_parameters g O) (rename_parameters g U) (wr g W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters g L) (pr g P) (rename_parameters g J) (pr g S)
 (rn g w) (rn g credit) (rn g h) (rn g n) (rn g C) (Var 1) (Var 0) (rn g d) (rn g D) (rn g u) (rn g V));
 [exact OM|exact FF|exact HH|exact PP|getH source|exact (mv _ BD)|exact PC|getH source|getH source|getH old].
Defined.
End ArithmeticFusedClosureCapture.
Print Assumptions ArithmeticFusedClosureCapture.funded.
Print Assumptions ArithmeticFusedClosureCapture.result_bounded.
