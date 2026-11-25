(** A positive head path loses at least its first step at a given physical
    greedy round. The shortened product path returns to the same fixed table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalizedFacts ArithmeticWeakTargetModelRecovery ArithmeticHeadPathProgram ArithmeticSuperdevelopmentBinder
 ArithmeticSuperdevelopment ArithmeticSuperdevelopmentTriangleNode ArithmeticFactTransport ArithmeticFusedZeroFrameProvider ArithmeticDomainSyntax ArithmeticProjectedRawInput
 ArithmeticTermTowerBounds ArithmeticFusedSymbolicRoundHeadStore ArithmeticFusedSymbolicRoundTriangle ArithmeticGuardedHeadStorePath ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicRoundHeadAdvance.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation pi:=(binary TPi). Local Abbreviation hp:=ArithmeticHeadPathProgram.fact. Local Abbreviation models:=ArithmeticFusedSymbolicRoundHeadStore.models.
Local Abbreviation weak:=ArithmeticWeakTargetModelRecovery.weak. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation capacity:=ArithmeticFusedSymbolicRoundHeadStore.capacity.
Local Abbreviation single:=ArithmeticGuardedHeadStorePath.single.
Definition next_product G C R T H A n y left right k z j Z (M:derives G (models C R T H))(price:derives G (Le (capacity A) C))
 (dn:derives G (Le n A))(dy:derives G (Le y A))(dk:derives G (Le k A))(sy:sc G n y)
 (res:ArithmeticGuardedHeadStorePath.path G n y (pi left right) k z j)
 (go:forall J f,ext G J f->forall l c d,derives J (Le l (rn f k))->derives J (hp (rn f C)(rn f H)(rn f n)(rn f y)l(pi c d))->derives J (rename_formula f Z)):derives G Z.
Proof.
 destruct res as [W R' V D N T' P H' mr mh mn mp pay dv path0].
 pose (s:=ArithmeticFusedSymbolicRoundHeadStore.recover _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mr mn mp M price dn dy (transitive _ _ _ _ pay dk)sy path0).
 eapply (ArithmeticSuperdevelopmentBinder.actual G false V R' (Succ W)D n left right z Z mh dv);intros J f m a b eq _ _.
 apply (go J f m (rn f j)a b (m _ pay));pose proof (m _ s) as t;rewrite ArithmeticHeadPathProgram.fact_rename in t.
 eapply ArithmeticFactTransport.transport;[|exact t];repeat split;first [apply eq_reflexivity|exact eq].
Qed.
Theorem advance (one:single) G p C R T H A n t c u k L B y Z (M:derives G (models C R T H))(mp:derives G (frame p))(price:derives G (Le (capacity A) C))
 (dn:derives G (Le n A))(dy:derives G (Le y A))(dk:derives G (Le k A))(sy:sc G n y)
 (w:derives G (weak C T n t c u))(tail:derives G (hp C H n u k (pi L B)))(o:derives G (obs p n t y))
 (go:forall J f,ext G J f->forall l a b,derives J (Le l (rn f k))->derives J (hp (rn f C)(rn f H)(rn f n)(rn f y)l(pi a b))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicRoundTriangle.advance G p C R C T n t c u y _ mp (and_left _ _ _ M)(and_left _ _ _ (and_right _ _ _ M)) w o).
 intros J f m V S D ms md su edge. pose proof (m _ M) as mm;rewrite ArithmeticFusedSymbolicRoundHeadStore.models_ren in mm.
 pose proof (m _ tail) as tail0;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in tail0.
 eapply (ArithmeticGuardedHeadStorePath.transport one J (rn f C)(rn f R)(rn f C)(rn f H)(rn f C)(rn f T)V V S D (rn f n)(rn f u)(rn f k)(pi(rn f L)(rn f B))(rn f y) _
 (and_left _ _ _ mm)(and_left _ _ _ (and_right _ _ _ mm))(and_right _ _ _ (and_right _ _ _ mm)) ms md su tail0 edge).
 intros K g v z j residual;rewrite binary_rename in residual;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (mv:=ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m v);pose proof (mv _ M) as comp;rewrite ArithmeticFusedSymbolicRoundHeadStore.models_ren in comp.
 pose proof (mv _ price) as cost;cbn [rename_formula] in cost;unfold capacity in cost;rewrite ArithmeticTermTowerBounds.iterate_rename in cost.
 repeat rewrite rename_term_comp in residual.
 eapply (next_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ comp cost (mv _ dn)(mv _ dy)(mv _ dk)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ mv sy)residual).
 intros I h more l a b pay ph;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in ph;repeat rewrite rename_term_comp in pay.
 exact (go I _ (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ mv more) l a b pay ph).
Qed.
End ArithmeticFusedSymbolicRoundHeadAdvance.
Print Assumptions ArithmeticFusedSymbolicRoundHeadAdvance.advance.
