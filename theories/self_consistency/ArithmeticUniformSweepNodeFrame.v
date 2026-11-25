(** In a structural branch the pass replaces the raw children and their
    decorations while retaining the parent grade and the binder domain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankStampShiftFrame ArithmeticRankedLabelCeiling ArithmeticRankedLabelViews ArithmeticRankedSubstitutionNodeData ArithmeticGuardedStampViews ArithmeticSelectedStampViews ArithmeticGuardedStampProgram ArithmeticSelectedStampProgram ArithmeticTypedEnvironmentSyntax ArithmeticUniformStampBounds ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformLexicalNodes ArithmeticUniformSweepStep ArithmeticUniformSweepNormal ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformSweepNodeFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation dom:=ArithmeticRankedLabelCeiling.domain.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation guards:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation first:=ArithmeticUniformRankedNodes.first.
Local Abbreviation second:=ArithmeticUniformRankedNodes.second.
Local Abbreviation step:=ArithmeticUniformSweepStep.step.
Local Abbreviation carries:=ArithmeticUniformSweepStep.carries.
Local Abbreviation sel:=ArithmeticUniformLexicalNodes.sel.
Local Abbreviation gd:=ArithmeticUniformLexicalNodes.gd.
Definition dest b v:=shape b (andb b v).
Definition out (b:bool) (s:fs) d x y l r h j (i:nat):=match i with 0=>d|2=>x|3=>y|4=>l|5=>r|8=>if b then h else j|9=>j|_=>s i end.
Definition header (b:bool) x:=if b then Eq Zero Zero else Not (ArithmeticTypedEnvironmentSyntax.lambda x).
Definition original (p:fs) k (s:fs):=row p (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k).
Definition left_step (p:fs) d k (s:fs) x a j:=step p d (s 1) (s 2) (s 4) (s 6) (first_flag k s) x a j.
Definition right_step (p:fs) d k (s:fs) x a j:=step p d (next (node k) (s 1)) (s 3) (s 5) (s 7) (second_flag k s) x a j.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition ceiling G p k s (M:derives G (models p)) (O:derives G (original p k s)):derives G (ArithmeticRankedLabelViews.row (p 5) (ArithmeticUniformStampObservers.ceiling_size p) (p 0) k s).
Proof. apply ArithmeticRankedLabelViews.view;first [get M|get O]. Defined.
Definition children G p b v s d x y l r h j (M:derives G (models p)) (HD:derives G (header b x)) (L:derives G (left_step p d (shape b v) s x l h)) (R:derives G (right_step p d (shape b v) s y r j)): 
 derives G (And (first p (dest b v) (out b s d x y l r h j)) (second p (dest b v) (out b s d x y l r h j))).
Proof.
 destruct b;[destruct v;apply and_intro;first [get L|get R]|].
 pose proof (and_left _ _ _ L) as full;pose proof (and_left _ _ _ full) as mark.
 assert (rm:derives G (model_at (pars p))) by get M.
 assert (eq0:derives G (Eq h Zero)) by (eapply (ArithmeticUniformSweepNormal.rigid_flag _ (pars p));[exact rm|exact mark|exact HD]).
 destruct v;apply and_intro;try (get R);apply and_intro;[|eapply and_right;exact full| |eapply and_right;exact full].
 all:eapply ArithmeticFactTransport.transport;[|exact mark];repeat split;first [apply eq_reflexivity|exact eq0|exact tt].
Qed.
Definition bound G p b v s d x y l r h j (M:derives G (models p)) (O:derives G (original p (shape b v) s)) (R:derives G (right_step p d (shape b v) s y r j)):
 derives G (ArithmeticUniformLexicalNodes.bound_body p b (out b s d x y l r h j)).
Proof.
 destruct b;[|apply eq_reflexivity].
 assert (gm:derives G (ArithmeticGuardedStampProgram.model (guards p) (p 9) (Succ(guards p)) (p 10))) by get M.
 pose proof (ceiling G p (shape true v) s M O) as lim.
 assert (old:derives G (gd p (s 1) (source (shape true v) s) (stamp (shape true v) s))) by get O.
 pose proof (ArithmeticGuardedStampViews.binder G (guards p) (p 9) (p 10) (s 1) (s 2) (s 3) (s 4) (s 5) (grade (shape true v) s) (s 10) v gm) as bind.
 assert (orig:derives G (sel p (Succ (s 1)) Zero (s 3) (s 5) (s 10))) by (eapply and_right;eapply and_right;apply bind;destruct v;exact old).
 eapply (ArithmeticUniformSweepStep.use G p (Succ(s 1)) (s 3) (s 5) y r Zero (s 10)).
 - destruct v;get R.
 - apply zero.
 - eapply transitive;[|apply ArithmeticUniformStampBounds.grade_room];eapply and_left;eapply and_right;exact lim.
 - apply zero.
 - exact orig.
Qed.
Definition tests G b v s d x y l r h j (T:derives G (constraints (shape b v) s)):derives G (constraints (dest b v) (out b s d x y l r h j)).
Proof. destruct b,v;try exact T;apply and_intro;[eapply and_left;exact T|apply and_intro;[eapply and_left;eapply and_right;exact T|apply eq_reflexivity]]. Defined.
Lemma out_ren b s d x y l r h j f i:ren f (out b s d x y l r h j) i=out b (ren f s) (rn f d) (rn f x) (rn f y) (rn f l) (rn f r) (rn f h) (rn f j) i.
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]],b;reflexivity. Qed.
End ArithmeticUniformSweepNodeFrame.
Print Assumptions ArithmeticUniformSweepNodeFrame.children.
Print Assumptions ArithmeticUniformSweepNodeFrame.bound.
