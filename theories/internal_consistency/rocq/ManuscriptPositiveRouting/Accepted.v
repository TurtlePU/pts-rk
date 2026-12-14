(** The actual tape action gives both the earlier paired certificate and
    the physical pass. Its successor degree and digit pay every cap
    address used by the bounded walk. *)
From ManuscriptPositiveRouting Require Import HitTyping Walk RoundBudget.
From ManuscriptRoundPropagation Require Actions.
From ManuscriptStableRound Require StableAction.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Theorem lower (get:HitTyping.service(RoundBudget.funding Var)):Actions.lower_peak.
Proof.
 intros G p v b H q q' k s h x y c prior local out.
 pose(z:=RoundBudget.head_range _ _ _ _ _ _ _ _ _ _ _ _ prior local).
 destruct prior as [old bm fit ev w wr SR PH covered raw sc labels actual].
 pose(e:=RoundBudget.parameters b H k old w SR PH v).
 pose(fixed:=L _ _ _ local);pose(mm:=L _ _ _(R _ _ _ local));pose(history:=R _ _ _(R _ _ _ local)).
 pose(m:=RoundBudget.setup _ _ _ _ _ _ _ _ _ _ fixed z bm fit covered (L _ _ _ actual) mm(L _ _ _ history)).
 pose(budget:=RoundBudget.funded G b H k old w SR PH v fixed fit covered).
 pose(src:=L _ _ _ ev);pose(row:=L _ _ _(R _ _ _ actual));pose(cap:=R _ _ _(R _ _ _(R _ _ _(R _ _ _ history)))).
 exact(Walk.lower G _ get e q(p 0)(p 1)(p 2)s h(p 3)(p 4)(p 5)x y c budget m src row cap z).
Qed.
Theorem positive (get:HitTyping.service(RoundBudget.funding Var)):StableAction.lower_positive.
Proof. intros G p v b H q q' k s h x y c P M pair pos;exact(lower get G p v b H q q' k s h x y c P M pair). Qed.
Print Assumptions lower.
Print Assumptions positive.
