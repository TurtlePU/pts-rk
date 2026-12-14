(** Recursive pass inputs use the exact occurrences selected in the original
    decorated node. Each child inherits its old rank row, degree bounds,
    lexical guards and actual scope from the one parent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankedLabelViews ArithmeticGuardedStampProgram ArithmeticGuardedStampViews ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformLexicalNodes ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepWitness ArithmeticUniformSweepInduction ArithmeticRankedOccurrenceInduction ArithmeticParallelPassObservation.
Module ArithmeticUniformSweepChildren.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term).
Local Abbreviation V:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation original:=ArithmeticUniformSweepNodeFrame.original.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation first:=ArithmeticUniformRankedNodes.first.
Local Abbreviation second:=ArithmeticUniformRankedNodes.second.
Local Abbreviation guard:=ArithmeticUniformLexicalNodes.gd.
Local Abbreviation scope:=ArithmeticUniformSweepInduction.scope.
Local Abbreviation origin:=ArithmeticUniformSweepWitness.origin.
Local Abbreviation output:=ArithmeticUniformSweepWitness.output.
Local Abbreviation request:=ArithmeticUniformSweepInduction.request.
Local Abbreviation action:=ArithmeticUniformSweepInduction.action.
Local Abbreviation fixed:=ArithmeticUniformSweepInduction.fixed.
Local Abbreviation pass:=ArithmeticUniformSweepInduction.pass.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition guards G p b v s (M:derives G (models p)) (P:derives G (original p (shape b v) s)):
 derives G (And (guard p (s 1) (s 2) (s 4)) (guard p (next (node (shape b v)) (s 1)) (s 3) (s 5))).
Proof.
 assert (gm:derives G (ArithmeticGuardedStampProgram.model (V p) (p 9) (Succ(V p)) (p 10))) by get M.
 assert (o:derives G (guard p (s 1) (source (shape b v) s) (stamp (shape b v) s))) by get P.
 destruct b.
 - pose proof (ArithmeticGuardedStampViews.binder G (V p) (p 9) (p 10) (s 1) (s 2) (s 3) (s 4) (s 5) (grade (shape true v) s) (s 10) v gm) as R.
   assert (D:=R ltac:(destruct v;exact o));apply and_intro;[get D|destruct v;get D].
 - eapply ArithmeticGuardedStampViews.application;[exact gm|destruct v;exact o].
Defined.
Theorem rows G p b v s (M:derives G (models p)) (P:derives G (original p (shape b v) s)) (D:data G (shape b v) (pars p) s):
 derives G (And (first p (shape b v) s) (second p (shape b v) s)).
Proof.
 pose proof (ArithmeticUniformSweepNodeFrame.ceiling G p (shape b v) s M P) as C;pose proof (guards G p b v s M P) as H.
 destruct b,v;destruct D as [L R];apply and_intro;apply and_intro;first [exact L|exact R|apply and_intro;[first [eapply and_left;do 2 eapply and_right;exact C|do 3 eapply and_right;exact C]|first [eapply and_left;exact H|eapply and_right;exact H]]].
Qed.
Definition origins A p k (s:fs):=And (origin A p (s 1) (s 2) (s 4) (s 6) (first_flag k s))
 (origin A p (next (node k) (s 1)) (s 3) (s 5) (s 7) (second_flag k s)).
Definition outputs A p d k (s:fs) x y:=And (output A p d (s 1) (s 2) (s 4) (s 6) (first_flag k s) x)
 (output A p d (next (node k) (s 1)) (s 3) (s 5) (s 7) (second_flag k s) y).
Theorem recurse G A e b v s x y (M:derives G (models (fixed e))) (P:derives G (original (fixed e) (shape b v) s))
 (D:data G (shape b v) (pars (fixed e)) s) (E:derives G (Eq (s 0) (Succ(e 4)))) (N:derives G (scope (fixed e) (s 1) (source (shape b v) s)))
 (O:derives G (origins A (fixed e) (shape b v) s))
 (L:derives G (obs (pass e) (s 1) (s 2) x)) (R:derives G (obs (pass e) (next (node (shape b v)) (s 1)) (s 3) y))
 (IL:derives G (action A e (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag (shape b v) s)))
 (IR:derives G (action A e (s 0) (next (node (shape b v)) (s 1)) (s 3) (s 5) (s 7) (second_flag (shape b v) s))):
 derives G (outputs A (fixed e) (e 4) (shape b v) s x y).
Proof.
 pose proof (rows G (fixed e) b v s M P D) as B.
 pose proof (ArithmeticScopeViews.node_children G (node (shape b v)) (fixed e 1) (fixed e 3) (s 1) (s 2) (s 3) (and_left _ _ _ M) ltac:(destruct b,v;exact N)) as S.
 apply and_intro;[eapply ArithmeticUniformSweepInduction.use;[exact IL|]|eapply ArithmeticUniformSweepInduction.use;[exact IR|]];
 apply and_intro;[exact E| |exact E|];apply and_intro;[apply and_intro;[eapply and_left;exact B|eapply and_left;exact O]|apply and_intro;[eapply and_left;exact S|exact L]|apply and_intro;[eapply and_right;exact B|eapply and_right;exact O]|apply and_intro;[eapply and_right;exact S|exact R]].
Qed.
End ArithmeticUniformSweepChildren.
Print Assumptions ArithmeticUniformSweepChildren.recurse.
