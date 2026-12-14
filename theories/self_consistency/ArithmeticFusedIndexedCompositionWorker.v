(** Select a fresh raw-interchange checker after the prices of all observed
    rows are known. Its input checker, raw worker and completion checker each
    cover the requested bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticDomainSyntax
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticOriginalModelExistence
 ArithmeticHereditaryFacts ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentModelSyntax
 ArithmeticIteratedEnvironmentModels ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalModelSyntax ArithmeticRawReplacementTotalModels
 ArithmeticRawInterchangeSetup ArithmeticRawInterchangeModelSyntax ArithmeticRawInterchangeModels ArithmeticTypedModelSyntax
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroModelChoice.
Module ArithmeticFusedIndexedCompositionWorker.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module S0:=ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup.
Module I:=ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Module R0:=ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup.
Module M:=ArithmeticRawInterchangeModelSyntax.ArithmeticRawInterchangeModelSyntax.
Module Y:=ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.
Module V:=ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Local Abbreviation rn:=rename_term. Local Abbreviation model b t:=(ArithmeticCheckerFacts.model b t (Succ b)).
Definition next G b X:=forall H f,V.move G H f->forall P,derives H (S0.conditions P)->
 derives H (Le (rn f b) (S0.bound P))->derives H (Le (rn f b) (S0.completion_bound P))->derives H (rename_formula f X).
Definition next_at G H f b X (mv:V.move G H f) (go:next G b X):next H (rn f b) (rename_formula f X).
Proof.
 intros D j act P ok small big;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticEquality.rename_term_comp in small,big;eapply go;[|exact ok|exact small|exact big].
 intros a ha;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply act,mv,ha.
Defined.
Definition at_total G b t Q X (original:derives G (model b t)) (total:derives G (R0.conditions Q))
 (sb:derives G (Le b (R0.source_bound Q))) (sc:derives G (Le (invoke Scope [b;b]) (R0.source_bound Q))) (go:next G b X):derives G X.
Proof.
 pose proof (ArithmeticRawInterchangeModels.construct G Q) as found.
 eapply eliminate;[|exact found];unfold raise.
 match goal with |-derives ?H _=>pose (mv:=V.raised 4 (M.cap Q) G _ : V.move G H (fun i=>4+i)) end.
 pose proof (mv _ original) as source;rewrite ArithmeticCheckerFacts.model_rename in source.
 pose proof (mv _ total) as tot;rewrite R0.conditions_rename in tot.
 pose proof (mv _ sc) as scope0;cbn [rename_formula] in scope0;rewrite ArithmeticCallSyntax.invoke_rename in scope0.
 pose (raw:=R0.up_parameters 4 Q). pose (p:=M.instance raw (up 4 b) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0)).
 eapply (go _ _ mv p).
 - eapply ArithmeticRawInterchangeModels.ready;[exact tot|exact source|exact (mv _ sb)|exact scope0|apply here].
 - eapply transitive;[exact (mv _ sb)|exact (R0.source_cover _ raw)].
 - eapply transitive;[exact (mv _ sb)|eapply transitive;[exact (R0.source_cover _ raw)|apply ArithmeticAdditionCancellation.extend_right]].
Defined.
Definition at_iterated G b t Q X (original:derives G (model b t)) (env:derives G (I.conditions Q))
 (sb:derives G (Le b (I.base_bound Q))) (sc:derives G (Le (invoke Scope [b;b]) (I.base_bound Q))) (go:next G b X):derives G X.
Proof.
 pose proof (ArithmeticRawReplacementTotalModels.construct G Q env) as found;eapply eliminate;[|exact found];unfold raise.
 match goal with |-derives ?H _=>pose (mv:=V.raised 3 (ArithmeticRawReplacementTotalModelSyntax.cap Q) G _ : V.move G H (fun i=>3+i)) end.
 pose proof (mv _ original) as source;rewrite ArithmeticCheckerFacts.model_rename in source.
 pose proof (mv _ sc) as scope0;cbn [rename_formula] in scope0;rewrite ArithmeticCallSyntax.invoke_rename in scope0.
 eapply (at_total _ (up 3 b) (up 3 t) (ArithmeticRawReplacementTotalModelSyntax.instance (I.up_parameters 3 Q) (Var 2) (Var 1) (Var 0)));
 [exact source|apply here|exact (mv _ sb)|exact scope0|exact (next_at _ _ _ _ _ mv go)].
Defined.
Definition base:=fun b=>Add b (invoke Scope [b;b]).
Lemma base_ren b f:rn f (base b)=base (rn f b).
Proof. unfold base;cbn [rename_term];rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition at_base G b t R N U J X (original:derives G (model b t)) (m:derives G (Y.point (base b) R N U J))
 (go:next G b X):derives G X.
Proof.
 pose (B:=Y.syntax_limit (base b)).
 pose proof (ArithmeticIteratedEnvironmentModels.construct G B (base b) R U (and_left _ _ _ m) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ m)))) as found.
 eapply eliminate;[|exact found];unfold raise.
 match goal with |-derives (?a::context 8 ?z ?base0) _=>pose (mv:=V.raised 8 z G a) end.
 pose proof (mv _ original) as source;rewrite ArithmeticCheckerFacts.model_rename in source.
 assert (sb:derives G (Le b B)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply Y.syntax_cover]).
 assert (sc:derives G (Le (invoke Scope [b;b]) B)) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply Y.syntax_cover]).
 pose proof (mv _ sc) as scope0;cbn [rename_formula] in scope0;rewrite ArithmeticCallSyntax.invoke_rename in scope0.
 match goal with |-derives (?a::?base0) _=>pose proof (here base0 a) as env end.
 eapply at_iterated;[exact source|exact env|exact (mv _ sb)|exact scope0|exact (next_at _ _ _ _ _ mv go)].
Defined.
Definition input G b t X (original:derives G (model b t)) (go:next G b X):derives G X.
Proof.
 eapply (ArithmeticFusedZeroModelChoice.typed G (base b) X);intros H f mv R N U J m _;rewrite base_ren in m.
 pose proof (mv _ original) as o;rewrite ArithmeticCheckerFacts.model_rename in o.
 eapply at_base;[exact o|exact m|exact (next_at _ _ _ _ _ mv go)].
Defined.
Definition construct G b X (go:next G b X):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G b (Succ b))|].
 unfold shift_formula;match goal with |-derives ?H _=>assert (mv:V.move G H S) by (intros a ha;apply under,renaming;exact ha) end.
 eapply (input _ (shift_term b) (Var 0));[eapply and_right;apply here|exact (next_at _ _ _ _ _ mv go)].
Defined.
End ArithmeticFusedIndexedCompositionWorker.
Print Assumptions ArithmeticFusedIndexedCompositionWorker.construct.
