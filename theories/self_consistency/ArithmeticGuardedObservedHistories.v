(** Compare arbitrary existing greedy histories of equal length after one
    optional development. All tables for the comparison are constructed
    from the given witnesses; there is no tower-segment premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSuccessorDeductions ArithmeticModelCarrier ArithmeticTermTowerBounds ArithmeticFusedZeroSelection
 ArithmeticFusedZeroFrameWitnesses ArithmeticParallelPassObservation ArithmeticObservedPassScope ArithmeticNormalHistorySyntax ArithmeticSuperdevelopment
 ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentPass ArithmeticSuperdevelopmentComparisonSupply ArithmeticProjectedRawInput ArithmeticGuardedHistoryComparison
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalReductionRigidity.
Module ArithmeticGuardedObservedHistories.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation rf:=rename_formula. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation cost:=ArithmeticObservedPassScope.cost. Local Abbreviation super:=ArithmeticSuperdevelopment.model. Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Opaque it.
Definition supply G (p:nat->term) C R V H n x y Z (mc:derives G (model C R (Succ C)))
 (mh:derives G (super V R (Succ C) H))(scope:sc G n x)(edge:derives G (pass V H n x y))
 (use:forall J f,mv G J f->forall w box A S D B F,derives J (pass A D (rn f n)(rn f x)(rn f y))->
 derives J (ArithmeticGuardedHistoryComparison.supplied (ren f p)(rn f n)(rn f x)w box A S D B F)->derives J (rf f Z)):derives G Z.
Proof.
 destruct scope as [I [T [mi start]]]. pose (a:=Add n (Exp(Succ(p 0)))). pose (w:=sum [a;cost p;I;C;V]).
 eapply (ArithmeticSuperdevelopmentComparisonSupply.supply G (it 26 w));intros J f A S D B F move ms md mb raw width wide sq.
 rewrite ArithmeticTermTowerBounds.iterate_rename in raw,width,wide,sq.
 pose proof (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 26 J (rn f w))
 (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 383 J (it 26 (rn f w))) width)) as paid.
 assert (pay:forall t,ArithmeticFusedZeroSelection.position t [a;cost p;I;C;V]->derives J (Le (rn f t) A)).
 { intros t pos;eapply transitive;[exact (move _ (ArithmeticFusedZeroSelection.component G _ t pos))|exact paid]. }
 pose proof (move _ mc) as mc0;rewrite model_rename in mc0. pose proof (move _ mh) as mh0;rewrite ArithmeticSuperdevelopment.model_rename in mh0.
 pose proof (move _ mi) as mi0;rewrite model_rename in mi0. pose proof (move _ start) as st;rewrite fact_rename in st.
 pose proof (move _ edge) as ee;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in ee.
 assert (leC:derives J (Le (rn f C) A)) by (apply pay;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]).
 eapply (use J f move (rn f w)(it 26(rn f w)) A S D B F).
 - eapply (ArithmeticSuperdevelopmentPass.lift J (rn f V) A);[apply pay;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|
   apply ArithmeticSuccessorDeductions.successor_monotone;exact leC|eapply ArithmeticModelCarrier.original_included;[exact leC|exact mc0|exact ms]|exact mh0|exact md|exact ee].
 - unfold ArithmeticGuardedHistoryComparison.supplied.
   apply and_intro;[exact ms|apply and_intro;[exact md|apply and_intro;[exact mb|]]].
   apply and_intro;[exact (move (Le a w) ltac:(unfold w;ArithmeticFusedZeroSelection.pick))|].
   apply and_intro;[rewrite <-ArithmeticObservedPassScope.cost_ren;apply pay;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|].
   apply and_intro;[eapply (ArithmeticModelCarrier.original_fact J (rn f I) A);[apply pay;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|exact mi0|exact ms|exact st]|].
   repeat first [exact raw|exact width|exact wide|exact sq|apply reflexive|apply and_intro].
Qed.
Theorem transport G p q C R V H n x y u v len L K Z (mp:derives G (frame p))(mq:derives G (frame q))(mc:derives G (model C R (Succ C)))
 (mh:derives G (super V R (Succ C) H))(scope:sc G n x)(edge:derives G (pass V H n x y))
 (left:derives G (hist (p 0)(p 5)n x u len L))(right:derives G (hist (q 0)(q 5)n y v len K))
 (use:forall J f,mv G J f->forall A S D,derives J (model A S (Succ A))->derives J (super A S (Succ A) D)->
 derives J (pass A D (rn f n)(rn f u)(rn f v))->derives J (rf f Z)):derives G Z.
Proof.
 eapply (supply G p C R V H n x y Z mc mh scope edge);intros J f move w box A S D B F e paid.
 pose proof (move _ mp) as m0;rewrite ArithmeticParallelPassObservation.frame_rename in m0. pose proof (move _ mq) as m1;rewrite ArithmeticParallelPassObservation.frame_rename in m1.
 pose proof (move _ left) as l0;rewrite ArithmeticNormalHistorySyntax.history_rename in l0. pose proof (move _ right) as r0;rewrite ArithmeticNormalHistorySyntax.history_rename in r0.
 eapply (use J f move A S D);[eapply and_left;exact paid|eapply and_left;eapply and_right;exact paid|].
 exact (ArithmeticGuardedHistoryComparison.compare J (ren f p)(ren f q) _ _ _ _ _ _ _ _ w box A S D B F m0 m1 e l0 r0 paid).
Qed.
Theorem normal G N p q C R V H n x y u v len L K (mn:derives G (conditions N))(mp:derives G (frame p))(mq:derives G (frame q))(mc:derives G (model C R (Succ C)))
 (mh:derives G (super V R (Succ C) H))(scope:sc G n x)(edge:derives G (pass V H n x y))
 (left:derives G (hist (p 0)(p 5)n x u len L))(right:derives G (hist (q 0)(q 5)n y v len K))(end0:derives G (nf N n u)):derives G (Eq u v).
Proof.
 eapply (transport G p q C R V H n x y u v len L K _ mp mq mc mh scope edge left right);intros J f move A S D ms md e.
 pose proof (move _ mn) as m0;rewrite conditions_rename in m0;pose proof (move _ end0) as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf0.
 exact (ArithmeticNormalReductionRigidity.normal_fixed J ArithmeticNormalReductionRigidity.Single A S (Succ A) Zero Zero _ _ _ _ _ D _ _ _
 (normal_model _ _ m0) md e (or_left _ _ _ nf0)).
Qed.
End ArithmeticGuardedObservedHistories.
Print Assumptions ArithmeticGuardedObservedHistories.normal.
