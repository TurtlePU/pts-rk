(** Physical frozen heads and the transparent outer conversion. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Settings Walk Recursion.
From ManuscriptPassPreservation Require Frozen.
From ManuscriptPassLabels Require LabelViews.
From ManuscriptOuterWalk Require Rules Answer Schema.
From ManuscriptOuterNodes Require Conversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Theorem sort:Rules.positive ax_sort.
Proof. intros G e a marks x y count;cbv zeta;intros m fund ih old pass kids guards pos.
 exact(Walk.frozen G e Frozen.sort_head(a 3)Zero _ _ _ _ _ m pass pos). Qed.
Theorem variable:Rules.positive ax_var.
Proof. intros G e a marks x y count;cbv zeta;intros m fund ih old pass kids guards pos.
 exact(Walk.frozen G e Frozen.variable_head(a 3)Zero _ _ _ _ _ m pass pos). Qed.
Theorem product:Rules.positive ax_pi.
Proof. intros G e a marks x y count;cbv zeta;intros m fund ih old pass kids guards pos.
 exact(Walk.frozen G e Frozen.product_head(ap(ap(TypingProgram.sort(a 3))(TypingProgram.sort(a 4)))(a 5))(a 6) _ _ _ _ _ m pass pos). Qed.
Theorem conversion:Rules.positive TypingProgram.conversion.
Proof.
 intros G e a marks x y count;cbv zeta;intros m fund ih old pass kids raw pos.
 change(derives G(Conversion.source e a marks)) in old.
 pose(lab:=LabelViews.conversion _ _ _ _ _ _ _ _ (Settings.old_labels _ _ m)(and_right _ _ _ old)).
 pose(sub:=and_intro _ _ _ (kids 0 _ _ eq_refl)lab).
 pose(r:=Schema.child _ _ (Conversion.key a)(a 5)_ _ _ _ _ _ _ _ _ _ m ih
  (child_code G CConversion[a 3;a 4;a 5;a 6]2 ltac:(cbn;lia))sub pass).
 change(derives G(Answer.result e(a 0)(a 1)(a 2)(Conversion.key a)(a 7)x y(a 4)(a 8))).
 eapply(Answer.read _ _ _ _ _ _ _ _ _ _ _ _ r);intros J f mv q l y0 ep picked.
 rewrite Answer.result_ren,Conversion.key_ren.
 pose proof(mv _ m)as M;rewrite HitTyping.models_ren in M.
 pose proof(mv _ fund)as F;rewrite Conversion.funding_ren in F.
 pose proof(mv _ old)as O;rewrite Conversion.source_ren in O.
 pose proof(mv _ pass)as P;change(derives J(rename_formula f(HitTyping.pass e(a 7)marks x y count)))in P;rewrite Recursion.pass_ren in P.
 exact(Conversion.write _ _ _ _ _ _ _ _ _ _ _ M F O P(Conversion.kids_move _ _ _ _ _ mv kids)picked).
Qed.
Print Assumptions conversion.
Print Assumptions product.
