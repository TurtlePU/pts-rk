(** The branch of PairDispatch for two principal applications. The
    operator typing, operand typing and both label rows are projections of
    the two inspected nodes, even when their result classifiers differ. *)
From Stdlib Require Import List Lia.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptGeneratedComparison Require ApplicationStep.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptFormationHeight Require Depth.
From ManuscriptHeightEquality Require Resources.
From ManuscriptSourceSix Require TaggerView.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerFacts.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation app:=SubjectTags.application_case.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Local Arguments CaseContext.height {G e tags p d C s T x l k a b}.
Local Arguments CaseContext.depth {G e tags p d C s T x l k a b}.
Definition parts (t:nat->term)i:=nth i[t 7;t 8;t 9;t 10;t 11;t 12]Zero.
Lemma children G e tags p d C s T x l a t (view:CaseContext.site G e tags p d C s T x l app a t):
 derives G(ApplicationStep.children e tags a(parts t)).
Proof.
 exact(and_intro _ _ _ (SelectedNode.children view 0 ltac:(cbn;lia))
   (and_intro _ _ _ (SelectedNode.children view 1 ltac:(cbn;lia))
   (and_intro _ _ _ (SelectedNode.tag_rows view 0 _ eq_refl)(SelectedNode.tag_rows view 1 _ eq_refl)))).
Qed.
Theorem compare G e tags h k z parent p q d C s T U x l y b n a t a' t'
 (slot:CaseContext.window G e tags h k z parent)
 (N:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (hp:derives G(Depth.tree(e 18)(e 19)p h))(hq:derives G(Depth.tree(e 18)(e 19)q k))
 (L:CaseContext.site G e tags p d C s T x l app a t)(R:CaseContext.site G e tags q d C s U y b app a' t'):
 CaseContext.output G e parent n T U x y.
Proof.
 destruct slot as [md rw sw inside at_start pay ih].
 destruct(CaseContext.fields L)as [ld [lc [ls lt]]]. destruct(CaseContext.fields R)as [rd [rc [rs rt]]].
 pose(P:=ApplicationStep.from_history G e tags a a' (parts t)(parts t')h k z parent md rw sw inside at_start pay ih
  (CaseContext.height L _ hp)(CaseContext.height R _ hq)
  (ArithmeticEquality.transitivity _ _ _ _ ld(symmetry _ _ _ rd))
  (ArithmeticEquality.transitivity _ _ _ _ lc(symmetry _ _ _ rc))
  (ArithmeticEquality.transitivity _ _ _ _ ls(symmetry _ _ _ rs))
  (SelectedNode.premises L)(SelectedNode.premises R)
  (children _ _ _ _ _ _ _ _ _ _ _ _ L)(children _ _ _ _ _ _ _ _ _ _ _ _ R)).
 exact(CaseContext.retarget _ _ _ _ _ _ _ _ _ _ _ _ _ _ (reflexive _ _)
  (CaseContext.depth L n(Resources.original _ _ md)N)lt rt (SelectedNode.full L)(SelectedNode.full R)P).
Qed.
Print Assumptions compare.
