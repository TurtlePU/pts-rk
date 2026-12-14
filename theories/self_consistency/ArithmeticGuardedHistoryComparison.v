(** Commute one optional development with two observed greedy histories.
    The two actual tables already bound their digits. Scoping in the fixed
    syntax table gives a uniform comparison independent of the sweep count. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAdditionOrder ArithmeticParallelPassObservation ArithmeticObservedPassScope
 ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticTermTowerBounds
 ArithmeticSuperdevelopmentSquareAt ArithmeticSuperdevelopmentSubstitutionScope ArithmeticParallelPassBounds ArithmeticTypedSourceGreedyReplay
 ArithmeticSuperdevelopmentFundedHistories ArithmeticSuperdevelopmentHistories ArithmeticTypedSourceSuperMonotonicity ArithmeticGuardedHistoryScope.
Module ArithmeticGuardedHistoryComparison.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation rf:=rename_formula. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation cost:=ArithmeticObservedPassScope.cost.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation super:=ArithmeticSuperdevelopment.model. Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation runs:=ArithmeticParallelPassBounds.runs. Local Abbreviation raw:=ArithmeticParallelPassBounds.raw.
Local Abbreviation data:=ArithmeticTypedSourceGreedyReplay.bound. Local Abbreviation limit:=ArithmeticSuperdevelopmentSubstitutionScope.limit.
Local Abbreviation law:=ArithmeticSuperdevelopmentSquareAt.law. Local Abbreviation pair:=ArithmeticSuperdevelopmentFundedHistories.pair.
Local Opaque it.
Definition supplied p n x w box A S H B F:=And (model A S (Succ A))(And (super A S (Succ A) H)(And (model B F (Succ B))
 (And (Le (Add n (Exp(Succ(p 0)))) w)(And (Le (cost p) A)(And (fact S (Succ A) Scope [n;x])(And (Le (it 26 w)box)
 (And (Le (raw box) A)(And (Le (it 383 box) A)(And (Le (limit (runs box) A) B)(law A H S (Succ A) F (Succ B)(data box))))))))))).
Lemma supplied_ren p n x w box A S H B F f:rf f (supplied p n x w box A S H B F)=
 supplied (ren f p)(rn f n)(rn f x)(rn f w)(rn f box)(rn f A)(rn f S)(rn f H)(rn f B)(rn f F).
Proof. unfold supplied;cbn [rf rename_formula];rewrite !model_rename,ArithmeticSuperdevelopment.model_rename,ArithmeticObservedPassScope.cost_ren,fact_rename,
 !ArithmeticTermTowerBounds.iterate_rename,ArithmeticParallelPassBounds.raw_rename,ArithmeticSuperdevelopmentSubstitutionScope.limit_rename,
 ArithmeticSuperdevelopmentSquareAt.law_rename;unfold data;cbn [rename_term];rewrite !ArithmeticParallelPassBounds.runs_rename,ArithmeticParallelPassBounds.forms_rename;reflexivity. Qed.
Local Ltac get h:=first [exact h|exact (and_left _ _ _ h)|let b:=constr:(and_right _ _ _ h) in get b].
Theorem compare G p q n x y u v len L K w box A S H B F (mp:derives G (frame p))(mq:derives G (frame q))
 (start:derives G (pass A H n x y))(left:derives G (hist (p 0)(p 5)n x u len L))(right:derives G (hist (q 0)(q 5)n y v len K))
 (s:derives G (supplied p n x w box A S H B F)):derives G (pass A H n u v).
Proof.
 eapply (ArithmeticSuperdevelopmentHistories.transport G (pair p q n len L K u v A H) x y);[|exact left|exact right|exact start].
 intros J f move i a b a1 b1 idx da db step ea eb. pose proof (move _ s) as sj;rewrite supplied_ren in sj.
 pose proof (move _ mp) as m0;rewrite ArithmeticParallelPassObservation.frame_rename in m0;pose proof (move _ mq) as m1;rewrite ArithmeticParallelPassObservation.frame_rename in m1.
 pose proof (move _ left) as lj;rewrite ArithmeticNormalHistorySyntax.history_rename in lj.
 pose proof (ArithmeticGuardedHistoryScope.at_digit J (ren f p)(rn f A)(rn f S)(rn f n)(rn f x)(rn f u)(rn f len)(rn f L)(Succ i)a m0 ltac:(get sj) ltac:(get sj) ltac:(get sj) lj idx da) as scope0.
 eapply (ArithmeticTypedSourceSuperMonotonicity.monotone J (rn f w)(rn f box)(ren f p)(ren f q)
 (rn f A)(rn f A)(rn f S)(rn f H)(rn f A)(rn f A)(rn f S)(rn f H)(rn f B)(rn f F)(rn f A)(rn f S)(rn f n) a b a1 b1);
 try first [get sj|exact m0|exact m1|exact scope0|exact step|apply or_right;exact ea|apply or_right;exact eb].
 eapply transitive with (t:=Add (rn f n)(Exp(Succ(rn f(p 0)))));[apply ArithmeticAdditionOrder.monotone;[apply reflexive|eapply ArithmeticNormalHistoryNodeSyntax.digit_range;exact da]|get sj].
Qed.
End ArithmeticGuardedHistoryComparison.
Print Assumptions ArithmeticGuardedHistoryComparison.compare.
