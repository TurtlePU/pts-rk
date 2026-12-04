(** The anchored equality conversions keep the physical membership of the recursive child. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedHandlers Require AnchorSlot Slot Convert Turn.
From ManuscriptSignedAnchor Require Entry Walk.
From ManuscriptSignedLogical Require Logical.
From ManuscriptAnnotatedEquality Require Fold Query Client.
From ManuscriptFinalConv Require Evidence.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation tr e p j:=(fact(e 1)(Succ(e 0))Tree[p;j]).
Theorem rule15:Walk.branch RuleGraph.conversion_eq.
Proof.
 intros G e c a cs w past located root ls guard tests.
 apply(AnchorSlot.funded G e c _ w),imp_intro.
 pose(w0:=Walk.weaken G (Le c(Query.trace e 20)) e w).
 eapply(AnchorSlot.open_child _ e c _ _ cs _ 0 _ w0 (under _ _ _ past)(under _ _ _ located)(here _ _)(under _ _ _ root)(under _ _ _ ls) ltac:(change(0<2);lia)).
 intros J f m p strict position row ih.
 change(derives J(tr(act f e)p(rn f(ej(a 0)(a 1)(a 4)(a 5)(a 6)))))in row.
 change(derives J(Query.task(act f e)p(rn f(ej(a 0)(a 1)(a 4)(a 5)(a 6)))))in ih.
 change(derives J(rename_formula f(Query.task e c(ej(a 0)(a 1)(a 4)(a 5)(a 7))))).
 rewrite Slot.task_ren,ArithmeticTypedSourceApplicationRules.ej_rename.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename in row,ih.
 exact(Convert.at_child _ _ _ _ _ _ _ _ _ _(Fold.move _ _ _ _ m w0)strict row ih).
Qed.
Print Assumptions rule15.

Theorem rule9:Walk.branch RuleGraph.symmetry.
Proof.
 intros G e c a cs w past located root ls guard tests.
 apply(AnchorSlot.funded G e c _ w),imp_intro.
 pose(w0:=Walk.weaken G (Le c(Query.trace e 20)) e w).
 eapply(AnchorSlot.open_child _ e c _ _ cs _ 0 _ w0 (under _ _ _ past)(under _ _ _ located)(here _ _)(under _ _ _ root)(under _ _ _ ls) ltac:(change(0<1);lia)).
 intros J f m p strict position row ih.
 change(derives J(tr(act f e)p(rn f(ej(a 0)(a 1)(a 4)(a 5)(a 6)))))in row.
 change(derives J(Query.task(act f e)p(rn f(ej(a 0)(a 1)(a 4)(a 5)(a 6)))))in ih.
 change(derives J(rename_formula f(Query.task e c(ej(a 0)(a 1)(a 5)(a 4)(a 6))))).
 rewrite Slot.task_ren,ArithmeticTypedSourceApplicationRules.ej_rename.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename in row,ih.
 exact(Turn.at_child Logical.reverse _ _ _ _ _ _ _ _ _(Fold.move _ _ _ _ m w0)strict row ih).
Qed.
Print Assumptions rule9.
