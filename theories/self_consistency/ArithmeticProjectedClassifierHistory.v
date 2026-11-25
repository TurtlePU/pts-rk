(** Compute a history for the inferred classifier of any original typing,
    including a classifier that exceeds its subject. Its original typing
    row supplies the depth and size used to pay for this computation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticDomainSyntax ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticProjectedNormalSweeps ArithmeticProjectedNestedHistories ArithmeticProjectedRawInput ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms
 ArithmeticTermTowerBounds ArithmeticParallelPassBounds ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticSourceStageSelection
 ArithmeticSourcePremiseInduction ArithmeticTypedModelSyntax ArithmeticTypingNormality ArithmeticScopeCarrier ArithmeticNormalCallBounds
 ArithmeticFusedZeroApplicationClosure ArithmeticAuxiliaryTypingConstructors.
Module ArithmeticProjectedClassifierHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nrm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation mods:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result.
Local Abbreviation ea:=ArithmeticSourcePremiseInduction.acted.
Definition origin G P n D t T X (M:derives G (mods P)) (Y:derives G (ty P n D t T))
 (go:forall J f Q,ext G J f->derives J (conditions Q)->derives J (nrm Q (rn f n)(rn f T))->derives J (rename_formula f X)):derives G X.
Proof.
 pose (s:=Add (normal_bound P)(syntax_bound P));pose (b:=ArithmeticScopeCarrier.scope_limit s);pose (c:=ArithmeticNormalCallBounds.both_head s s).
 eapply (ArithmeticSourceModelWitnesses.with_model G (Add b c));intros J f R N Z A m _ _ _ _ mm.
 pose (Q:=ArithmeticTypedModelSyntax.instance (rn f (Add b c)) R N Z A).
 pose proof (m _ Y) as yy;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in yy.
 pose proof (m _ M) as mf;rewrite ArithmeticTypedSourceTransfer.models_rename in mf.
 eapply (go J f Q m);[exact mm|];eapply ArithmeticTypingNormality.type_normal;
 [| |eapply and_left;exact mf|exact (original_model J Q mm)|eapply and_right;exact mf|exact (normal_model J Q mm)|exact yy].
 - eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];pose proof (m _ (ArithmeticAdditionCancellation.extend_right G b c)) as z;
   cbn [rename_formula] in z;unfold b in z;rewrite ArithmeticScopeCarrier.scope_limit_rename in z;exact z.
 - eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];pose proof (m _ (ArithmeticDigitBounds.extend_left G b c)) as z;
   cbn [rename_formula] in z;unfold c in z;rewrite ArithmeticFusedZeroApplicationClosure.both_rename in z;exact z.
Qed.
Theorem classifier G e mid r v p Q n k x C t T X (W:paid G e mid r v) (P:derives G (ready (dst v) p))
 (M:derives G (mods (at_model mid))) (V:derives G (mods Q)) (A:derives G (nrm Q n x)) (TY:derives G (ty (at_model mid)(Succ n) C t T))
 (K:derives G (Le k n)) (U:derives G (Le x (it 21 (src mid))))
 (go:forall J f y u H,ext G J f->val J (rn f (it 21 (src mid)))(rn f n)(rn f k)(rn f x)(rn f T) y->
 derives J (trace (rn f (dst v))(act f p)(rn f n) y (rn f r) u H)->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (ArithmeticProjectedSweepWindow.source_bound _ _ _ _ _ W) as b.
 assert (cn:derives G (Le n (src mid))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing [Succ n;C;t;T] 0 TY)|exact b]).
 assert (ct:derives G (Le T (src mid))) by (eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing [Succ n;C;t;T] 3 TY)|exact b]).
 eapply origin;[exact M|exact TY|];intros J f Q' m mm nf.
 pose proof (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m W) as ww.
 eapply (ArithmeticProjectedNormalSweeps.normal J (ea f e)(moved f mid)(rn f r)(rn f v)(act f p) Q' (rename_parameters f Q)(rn f n)(rn f k)(rn f x)(rn f T));
 [exact ww| |apply ArithmeticTypedSourceTransfer.joint;exact mm| | |exact nf|exact (m _ K)| | | |].
 - pose proof (m _ P) as z;rewrite ArithmeticParallelPassBounds.ready_rename in z;unfold dst in z;rewrite ArithmeticTermTowerBounds.iterate_rename in z;exact z.
 - pose proof (m _ V) as z;rewrite ArithmeticTypedSourceTransfer.models_rename in z;exact z.
 - pose proof (m _ A) as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;exact z.
 - pose proof (m _ cn) as z;cbn [rename_formula] in z;rewrite ArithmeticProjectedNormalSweeps.source_ren in z;exact z.
 - pose proof (m _ ct) as z;cbn [rename_formula] in z;rewrite ArithmeticProjectedNormalSweeps.source_ren in z;exact z.
 - pose proof (m _ U) as z;cbn [rename_formula] in z;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in z;exact z.
 - intros L g y u H h raw steps;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   eapply (go L (fun i=>g(f i)) y u H (ArithmeticSourceStageSelection.compose _ _ _ _ _ m h)).
   + unfold src in raw|-*;cbn [digit moved] in raw|-*;repeat rewrite ArithmeticTermTowerBounds.iterate_rename in raw|-*;repeat rewrite ArithmeticEquality.rename_term_comp in raw;exact raw.
   + eapply (eq_rect _ (derives L) steps);unfold trace,act,dst;repeat rewrite ArithmeticTermTowerBounds.iterate_rename;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
End ArithmeticProjectedClassifierHistory.
Print Assumptions ArithmeticProjectedClassifierHistory.classifier.
