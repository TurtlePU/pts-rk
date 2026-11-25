(** Choose the environment offset graphs before pricing the subject induction.
    Their visible image bound depends on the input data and shift horizon.
    It is independent of every later compact worker and typing observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainDeductions ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOriginalModelExistence ArithmeticHereditaryFacts ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticFiniteSetActions ArithmeticUniformRawReplacement ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticIteratedEnvironmentModels ArithmeticIteratedEnvironmentModelSyntax
 ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroSelection.
Module ArithmeticFusedFutureMapChoice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module L:=ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup.
Module U:=ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Module B:=ArithmeticIteratedEnvironmentBounds.ArithmeticIteratedEnvironmentBounds.
Module S:=ArithmeticFusedZeroSelection.ArithmeticFusedZeroSelection.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation src:=ArithmeticUniformRawReplacement.data_limit.
Local Abbreviation recover:=ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit.
Local Abbreviation rn:=rename_term.
Definition base w h:=Add h (recover (src w)).
Definition visible w h:=S.sum [w;Add w h;B.map_limit (base w h) (src w)].
Definition carriers w h:=B.completion_limit (base w h) (src w).
Definition ready L0 w h:=And (L.conditions L0) (And (ArithmeticOffsetEnvironmentCoherenceSyntax.cover L0)
 (And (Le (recover (L.source_bound L0)) (L.base_bound L0)) (And (Le (src w) (L.source_bound L0))
 (And (Le h (L.base_bound L0)) (And (Le (L.map_bound L0) (visible w h))
 (And (Le (L.completion_bound L0) (carriers w h)) (Le (L.target_bound L0) (carriers w h)))))))).
Lemma base_ren w h f:rn f (base w h)=base (rn f w) (rn f h).
Proof. unfold base;cbn [rename_term];rewrite ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit_rename,ArithmeticUniformRawReplacement.data_limit_rename;reflexivity. Qed.
Lemma visible_ren w h f:rn f (visible w h)=visible (rn f w) (rn f h).
Proof. unfold visible,S.sum;cbn [fold_right rename_term];rewrite B.map_limit_rename,base_ren,ArithmeticUniformRawReplacement.data_limit_rename;reflexivity. Qed.
Lemma carriers_ren w h f:rn f (carriers w h)=carriers (rn f w) (rn f h).
Proof. unfold carriers;rewrite B.completion_limit_rename,base_ren,ArithmeticUniformRawReplacement.data_limit_rename;reflexivity. Qed.
Lemma ready_ren L0 w h f:rename_formula f (ready L0 w h)=ready (L.rename_parameters f L0) (rn f w) (rn f h).
Proof. unfold ready;cbn [rename_formula];rewrite L.conditions_rename,ArithmeticOffsetEnvironmentCoherenceSyntax.cover_rename,
 ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit_rename,ArithmeticUniformRawReplacement.data_limit_rename,visible_ren,carriers_ren;reflexivity. Qed.
Definition read G w h R T A O C V M F X I
 (H:derives G (ArithmeticIteratedEnvironmentModelSyntax.point (base w h) (src w) R T A O C V M F X I)):
 derives G (ready (U.offset_parameters (B.instance (base w h) (src w) R T A O C V M F X I)) w h).
Proof. unfold ready;apply and_intro;[exact (U.offset_conditions _ _ H)|apply and_intro;[exact (U.offset_shift_cover _ _ H)|]].
 apply and_intro;[apply ArithmeticDigitBounds.extend_left|apply and_intro;[apply reflexive|apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|]]].
 apply and_intro;[unfold visible;S.pick|apply and_intro;apply reflexive].
Defined.
Definition maps G w h R T X (MR:derives G (ArithmeticCheckerFacts.model (base w h) R (Succ (base w h))))
 (MT:derives G (ArithmeticHereditaryFacts.model (src w) R (Succ (base w h)) T (Succ (src w))))
 (next:forall K f,mv G K f->forall L0,derives K (ready L0 (rn f w) (rn f h))->derives K (rename_formula f X)):derives G X.
Proof.
 pose proof (ArithmeticIteratedEnvironmentModels.construct G (base w h) (src w) R T MR MT) as H.
 eapply eliminate;[|exact H].
 eapply (next _ (fun i=>8+i) (ArithmeticFusedZeroFrameWitnesses.raised 8 _ G _) _),read.
 match goal with |-derives (?A::?J) _=>pose proof (here J A) as A0;unfold up in A0;rewrite base_ren,ArithmeticUniformRawReplacement.data_limit_rename in A0;exact A0 end.
Defined.
Definition with_source G w h R X (MR:derives G (ArithmeticCheckerFacts.model (base w h) R (Succ (base w h))))
 (next:forall K f,mv G K f->forall L0,derives K (ready L0 (rn f w) (rn f h))->derives K (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (src w) R (Succ (base w h)) (Succ (src w)))|].
 match goal with |-derives ?K _=>assert (m:mv G K Datatypes.S) by (intros Y HY;apply under,renaming;exact HY) end.
 pose proof (m _ MR) as MM;rewrite ArithmeticCheckerFacts.model_rename in MM;cbn [rename_term] in MM;rewrite base_ren in MM.
 eapply (maps _ (shift_term w) (shift_term h) (shift_term R) (Var 0));[exact MM|match goal with |-derives (?A::?J) _=>pose proof (and_right _ _ _ (here J A)) as Q;unfold shift_term in *;cbn [rename_term] in Q;rewrite base_ren,ArithmeticUniformRawReplacement.data_limit_rename in Q;exact Q end|].
 intros K f a L0 HH;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (next _ (fun j=>f (Datatypes.S j))).
 - intros Y HY;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply a,m,HY.
 - unfold shift_term in HH;rewrite !ArithmeticEquality.rename_term_comp in HH;exact HH.
Defined.
Definition construct G w h X
 (next:forall K f,mv G K f->forall L0,derives K (ready L0 (rn f w) (rn f h))->derives K (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (base w h) (Succ (base w h)))|].
 match goal with |-derives ?K _=>assert (m:mv G K Datatypes.S) by (intros Y HY;apply under,renaming;exact HY) end.
 eapply (with_source _ (shift_term w) (shift_term h) (Var 0));[match goal with |-derives (?A::?J) _=>pose proof (and_right _ _ _ (here J A)) as Q;unfold shift_term in *;cbn [rename_term] in Q;rewrite base_ren in Q;exact Q end|].
 intros K f a L0 HH;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (next _ (fun j=>f (Datatypes.S j))).
 - intros Y HY;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply a,m,HY.
 - unfold shift_term in HH;rewrite !ArithmeticEquality.rename_term_comp in HH;exact HH.
Defined.
End ArithmeticFusedFutureMapChoice.
Print Assumptions ArithmeticFusedFutureMapChoice.construct.
