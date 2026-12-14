(** Both original high source rules fund the hidden history in the same
    stage. The subject and congruence modes share its application proof. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticSourceLocations
 ArithmeticSourceStageConstruction ArithmeticProjectedSweepWindow ArithmeticSourceBinderTrip ArithmeticSourceBetaLeafCases ArithmeticSourceApplicationObservations
 ArithmeticSourceApplicationSelection ArithmeticProjectedNormalSweeps ArithmeticParallelPassBounds ArithmeticParallelPassModels ArithmeticSourceModelWitnesses
 ArithmeticSourcePremiseInduction.
Module ArithmeticDevelopedSourceWindow.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation fund:=ArithmeticSourceStageConstruction.funded. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Record source G e mid len v:=Source {window:paid G e mid len v; original:derives G(fund e mid)}.
Definition beta G e a b c r d i k w p wa wc wt wx v q j h u z (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z):
 source G e w(p 12)v.
Proof. constructor;[exact(ArithmeticProjectedSweepWindow.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)|destruct obs as [[tr orig bg rr da dc dt dx] grade digit frame subject classifier];exact(ArithmeticSourceBinderTrip.body_paid tr)]. Qed.
Definition application G b e mid stop r d h C p w s mode v q j k u z (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z):
 source G e mid(w 15)v.
Proof.
 destruct obs as [basis data digit frame subject classifier].
 pose(room:=ArithmeticSourceApplicationSelection.window _ _ _ _ _ _ _ _ _ _ _ _ _ 1178 ltac:(lia) basis data).
 destruct basis as [cert sg funded end0 spare code raw grade declarations];constructor;[exact(ArithmeticProjectedSweepWindow.build G e mid stop(w 15)v sg funded end0 room digit)|exact funded].
Qed.
Definition tables G e mid len v X (src:source G e mid len v)(go:forall J f pass,mv G J f->paid J(act f e)(moved f mid)(rn f len)(rn f v)->
 derives J(fund(act f e)(moved f mid))->derives J(ready(dst(rn f v))pass)->derives J(rename_formula f X)):derives G X.
Proof.
 destruct src as [w funded];eapply(ArithmeticParallelPassModels.all_tables G(dst v));intros J f pass m _ tb.
 eapply(go J f pass m (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m w));[pose proof(m _ funded)as h;rewrite ArithmeticSourceStageConstruction.funded_rename in h;exact h|].
 unfold dst in tb|-*;rewrite ArithmeticTermTowerBounds.iterate_rename in tb;exact tb.
Qed.
End ArithmeticDevelopedSourceWindow.
Print Assumptions ArithmeticDevelopedSourceWindow.beta.
Print Assumptions ArithmeticDevelopedSourceWindow.application.
Print Assumptions ArithmeticDevelopedSourceWindow.tables.
