(** The two binder branches and all four rigid-function branches of the
    actual greedy pass preserve the full fixed-observer invariant. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankStampShiftFrame ArithmeticRankedLabelCeiling ArithmeticRankedLabelViews ArithmeticRankedSubstitutionNodeData ArithmeticGuardedStampViews ArithmeticSelectedStampViews ArithmeticGuardedStampProgram ArithmeticSelectedStampProgram ArithmeticTypedEnvironmentSyntax ArithmeticOffsetShiftEnvelopes ArithmeticUniformStampBounds ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformLexicalNodes ArithmeticUniformSweepStep ArithmeticUniformSweepNodeFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticUniformSweepStructural.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformSweepNodeFrame.ArithmeticUniformSweepNodeFrame.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation dom:=ArithmeticRankedLabelCeiling.domain.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation guards:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation scope:=ArithmeticUniformRankedNodes.scope.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation step:=ArithmeticUniformSweepStep.step.
Local Abbreviation carries:=ArithmeticUniformSweepStep.carries.
Local Abbreviation sel:=ArithmeticUniformLexicalNodes.sel.
Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Record frame G (p:fs) b v s d x y l r h j:=Frame {
 observer:derives G (models p);
 prev:derives G (original p (shape b v) s);
 old_tests:derives G (constraints (shape b v) s);
 paid:derives G (Le d (p 2));
 scoped:derives G (scope p (dest b v) (out b s d x y l r h j));
 actual_head:derives G (header b x);
 left:derives G (left_step p d (shape b v) s x l h);
 right:derives G (right_step p d (shape b v) s y r j)
}.
Definition raw_ren b v s d x y l r h j f:rn f (source (dest b v) (out b s d x y l r h j))=source (dest b v) (out b (ren f s) (rn f d) (rn f x) (rn f y) (rn f l) (rn f r) (rn f h) (rn f j)).
Proof. rewrite ArithmeticRankStampShiftFrame.source_rename;destruct b,v;reflexivity. Qed.
Definition label_ren b v s d x y l r h j f:rn f (stamp (dest b v) (out b s d x y l r h j))=stamp (dest b v) (out b (ren f s) (rn f d) (rn f x) (rn f y) (rn f l) (rn f r) (rn f h) (rn f j)).
Proof. rewrite ArithmeticRankStampShiftFrame.stamp_rename;destruct b,v;reflexivity. Qed.
Definition lift G p b v s d x y l r h j K f (a:ext G K f) (F:frame G p b v s d x y l r h j):frame K (ren f p) b v (ren f s) (rn f d) (rn f x) (rn f y) (rn f l) (rn f r) (rn f h) (rn f j).
Proof.
 destruct F as [m o t D sc hd L R];constructor.
 - pose proof (a _ m) as q;rewrite ArithmeticUniformStampObservers.models_ren in q;exact q.
 - pose proof (a _ o) as q;unfold original in q;rewrite ArithmeticUniformStampObservers.row_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename in q;exact q.
 - destruct b,v;exact (a _ t).
 - exact (a _ D).
 - pose proof (a _ sc) as q;unfold scope in q;rewrite ArithmeticCheckerFacts.fact_rename in q;cbn [map] in q;rewrite raw_ren in q;exact q.
 - destruct b;[exact (a _ hd)|pose proof (a _ hd) as q;unfold header,Not in q;cbn [rename_formula] in q;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in q;exact q].
 - pose proof (a _ L) as q;unfold left_step in q;rewrite ArithmeticUniformSweepStep.step_ren in q;destruct b,v;exact q.
 - pose proof (a _ R) as q;unfold right_step in q;rewrite ArithmeticUniformSweepStep.step_ren,next_rename in q;destruct b,v;exact q.
Defined.
Definition parent_row G p b v s d x y l r h j (F:frame G p b v s d x y l r h j):derives G (original p (dest b v) (out b s d x y l r h j)).
Proof.
 destruct F as [m o t D sc hd L R];pose proof (ceiling G p (shape b v) s m o) as bounds;pose proof (children G p b v s d x y l r h j m hd L R) as both.
 eapply (ArithmeticUniformLexicalNodes.rebuild G p b (andb b v) (out b s d x y l r h j));[exact m|exact sc|exact D| | |exact (tests _ _ _ _ _ _ _ _ _ _ _ t)|eapply and_left;exact both|eapply and_right;exact both|exact (bound _ _ _ _ _ _ _ _ _ _ _ _ m o R)].
 - destruct b,v;get bounds.
 - destruct b,v;get bounds.
Qed.
Definition inherit_at G p b v s d x y l r h j i g (F:frame G p b v s d x y l r h j) (I:derives G (Le i (rank p))) (V:derives G (Le g (rank p))) (N:derives G (Le i (s 1)))
 (Before:derives G (sel p (s 1) i (source (shape b v) s) (stamp (shape b v) s) g)):
 derives G (sel p (s 1) i (source (dest b v) (out b s d x y l r h j)) (stamp (dest b v) (out b s d x y l r h j)) g).
Proof.
 pose proof (and_left _ _ _ (parent_row G p b v s d x y l r h j F)) as par;destruct F as [m o t D sc hd L R].
 pose (k:=shape b v);pose (q:=node k);pose (w:=out b s d x y l r h j);pose proof (children G p b v s d x y l r h j m hd L R) as both;pose proof (ceiling G p k s m o) as bounds.
 assert (sm:derives G (ArithmeticSelectedStampProgram.model (guards p) (p 6) (Succ(limit(p 1))) (p 9))) by get m.
 assert (old:derives G (And (sel p (s 1) i (s 2) (s 4) g) (sel p (next q (s 1)) (next q i) (s 3) (s 5) g))).
 { destruct b,v;first [eapply (ArithmeticSelectedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ _ _ _ true);[exact sm|exact Before]|eapply (ArithmeticSelectedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ _ _ _ false);[exact sm|exact Before]|eapply ArithmeticSelectedStampViews.application;[exact sm|exact Before]]. }
 assert (n2:derives G (Le (next q i) (next q (s 1)))) by (destruct b,v;first [exact N|apply ArithmeticSuccessorDeductions.successor_monotone;exact N]).
 assert (i2:derives G (Le (next q i) (rank p))) by (eapply transitive;[exact n2|exact (ArithmeticRankedCompactRows.field G (pars p) d (next q (s 1)) y r (s 7) j 1 (and_left _ _ _ (and_left _ _ _ R)))]).
 assert (right_out:derives G (sel p (next q (s 1)) (next q i) y r g)).
 { eapply (ArithmeticUniformSweepStep.use _ p _ _ _ _ _ _ _);[get R|exact i2|exact V|exact n2|eapply and_right;exact old]. }
 eapply (ArithmeticUniformLexicalNodes.selected G p b (andb b v) w i g);[exact m|exact par|eapply and_left;exact both|eapply and_right;exact both| |exact I|exact V| |].
 - destruct b,v;get bounds.
 - eapply (ArithmeticUniformSweepStep.use _ p _ _ _ _ _ _ _);[get L|exact I|exact V|exact N|eapply and_left;exact old].
 - destruct b,v;exact right_out.
Qed.
Theorem advance G p b v s d x y l r h j (F:frame G p b v s d x y l r h j):derives G (step p d (s 1) (source (shape b v) s) (stamp (shape b v) s) (grade (shape b v) s) (flag (shape b v)) (source (dest b v) (out b s d x y l r h j)) (stamp (dest b v) (out b s d x y l r h j)) (flag (dest b v))).
Proof.
 apply and_intro.
 - pose proof (parent_row _ _ _ _ _ _ _ _ _ _ _ _ F) as o;destruct b,v;exact o.
 - apply and_intro.
   + apply and_intro;[destruct b,v;first [apply or_left,eq_reflexivity|apply or_right,eq_reflexivity]|apply imp_intro,or_left;destruct b,v;apply here].
   + apply ArithmeticUniformSweepStep.build;intros K f mv i g I V N pr;rewrite ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in pr;rewrite raw_ren,label_ren.
     eapply (inherit_at K (ren f p) b v (ren f s) (rn f d) (rn f x) (rn f y) (rn f l) (rn f r) (rn f h) (rn f j) i g (lift G p b v s d x y l r h j K f mv F) I V N pr).
Qed.
End ArithmeticUniformSweepStructural.
Print Assumptions ArithmeticUniformSweepStructural.advance.
