(** The first physical round absorbs the first head step. Its residual
    begins at the literal intermediate of that head step. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticWeakTargetModelRecovery ArithmeticGuardedSweepAbsorption
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackScopes ArithmeticWeakSuperdevelopment ArithmeticContextualBetaRules ArithmeticTermTowerBounds
 ArithmeticProjectedRawInput ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassObservation ArithmeticSuperdevelopmentComparisonTables
 ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameProvider ArithmeticDomainSyntax.
Module ArithmeticFusedSymbolicRoundTriangle.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation mod W R:=(model W R (Succ W)). Local Abbreviation norm W R N T:=(ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)).
Local Abbreviation weak:=ArithmeticWeakTargetModelRecovery.weak. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation graph:=ArithmeticSuperdevelopment.model. Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation budget:=ArithmeticContextualBetaRules.budget. Local Abbreviation limit:=ArithmeticReadbackScopeBounds.limit.
Definition scopes G W R N T n t c u Z (mr:derives G (mod W R))(mn:derives G (norm W R N T))(w:derives G (weak N T n t c u))
 (go:forall J f,ext G J f->sc J (rn f n)(rn f t)->sc J (rn f n)(rn f u)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticProjectedRawInput.fresh G (limit W N));intros J f R0 m mR;rewrite ArithmeticReadbackScopeBounds.limit_rename in mR.
 pose proof (m _ mr) as r;rewrite model_rename in r;pose proof (m _ mn) as k;rewrite ArithmeticNormalizedFacts.model_rename in k.
 pose proof (m _ w) as a;rewrite ArithmeticWeakTargetModelRecovery.weak_rename in a.
 pose (both:=fun b=>ArithmeticReadbackScopes.scoped J ArithmeticReadbackScopeSyntax.WeakRead b (rn f N)(rn f W)(limit(rn f W)(rn f N))(rn f R)(rn f T)R0
 (rn f n)(rn f t)(rn f c)(rn f u)(reflexive _ _)r mR k a).
 eapply (go J f m);[exists (limit(rn f W)(rn f N)),R0;split;[exact mR|exact (both false)]|exists (limit(rn f W)(rn f N)),R0;split;[exact mR|exact (both true)]].
Qed.
Theorem advance G p W R N T n t c u y Z (mp:derives G (frame p))(mr:derives G (mod W R))(mn:derives G (norm W R N T))
 (w:derives G (weak N T n t c u))(o:derives G (obs p n t y))
 (go:forall J f,ext G J f->forall B S H,derives J (mod B S)->derives J (graph B S (Succ B)H)->sc J (rn f n)(rn f u)->
 derives J (pass B H (rn f n)(rn f u)(rn f y))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (scopes G W R N T n t c u _ mr mn w);intros J f m st su.
 eapply (ArithmeticSuperdevelopmentComparisonTables.super_table J (budget(rn f N))(rn f R)(Succ(rn f W)));intros K g H v mh.
 unfold budget in mh;rewrite ArithmeticTermTowerBounds.iterate_rename in mh;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (v0:=ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m v);pose (h:=fun i=>g(f i)).
 cbn [rename_term] in mh;rewrite !rename_term_comp in mh.
 pose proof (v0 _ mp) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm.
 pose proof (v0 _ mr) as rr;rewrite model_rename in rr;pose proof (v0 _ mn) as nn;rewrite ArithmeticNormalizedFacts.model_rename in nn.
 pose proof (v0 _ w) as ww;rewrite ArithmeticWeakTargetModelRecovery.weak_rename in ww;pose proof (v0 _ o) as oo;rewrite ArithmeticParallelPassObservation.obs_rename in oo.
 pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ v st) as s0;rewrite !rename_term_comp in s0.
 pose (one:=ArithmeticWeakSuperdevelopment.read K (rn h N)(budget(rn h N))(rn h R)(Succ(rn h W))(rn h T)H(rn h n)(rn h t)(rn h c)(rn h u) mh (reflexive _ _) nn ww).
 eapply (ArithmeticGuardedSweepAbsorption.triangle K (ren h p) _ _ _ _ _ _ _ _ _ rr mh mm s0 one oo);intros I j l B S H1 rb hb end0.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in end0.
 eapply (go I _ (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ v0 l) B S H1 rb hb);[|exact end0].
 pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ v l)su) as s1;rewrite !rename_term_comp in s1;exact s1.
Qed.
End ArithmeticFusedSymbolicRoundTriangle.
Print Assumptions ArithmeticFusedSymbolicRoundTriangle.advance.
