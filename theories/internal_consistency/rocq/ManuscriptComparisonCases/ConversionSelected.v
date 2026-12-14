(** The opposite occurrence keeps its selected height while the physical
    type child is compared and its signed classifier edge is interpreted. *)
From Stdlib Require Import List Lia.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptGeneratedComparison Require ApplicationStep ConversionStep.
From ManuscriptFormationHeight Require Depth.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Local Arguments CaseContext.depth {G e tags p d C s T x l k a b}.
Local Arguments CaseContext.height {G e tags p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Abbreviation side:=ConversionStep.side.
Theorem compare G (left:bool) e tags h k z parent p peer d C s T U x l y b n a t
 (win:CaseContext.window G e tags(side left h k)(side left k h)z parent)
 (N:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (hp:derives G(Depth.tree(e 18)(e 19)p h))(hq:derives G(Depth.tree(e 18)(e 19)peer k))
 (view:CaseContext.site G e tags p d C s T x l SubjectTags.conversion_case a t)
 (other:derives G(fact(e 1)(Succ(e 0))Tree[peer;tj d C s U]))
 (row:derives G(SubjectTags.row(Storage.ceiling(e 0))tags peer y b)):
 CaseContext.output G e parent n(side left T U)(side left U T)(side left x y)(side left y x).
Proof.
 destruct win as [md _ _ inside digit pay hist].
 destruct(CaseContext.fields view)as [ld [lc [ls lt]]].
 pose(peer_row:=ApplicationStep.aligned _ _ _ _ _ _ _ _ _ _ _ other(symmetry _ _ _ ld)(symmetry _ _ _ lc)(symmetry _ _ _ ls)).
 pose(P:=ConversionStep.from_history G left e tags a(t 7)(t 8)peer h k z parent U(t 9)(t 10)y b md inside digit pay hist
  (CaseContext.height view _ hp)hq(SelectedNode.premises view)(SelectedNode.children view 0 ltac:(cbn;lia))
  (SelectedNode.children view 1 ltac:(cbn;lia))peer_row(SelectedNode.tag_rows view 0 _ eq_refl)row).
 destruct left;eapply(CaseContext.retarget _ _ _ _ _ _ _ _ _ _ _ _ _ _ (reflexive _ _)
  (CaseContext.depth view n(Resources.original _ _ md)N));try exact P;
 first[exact lt|exact(SelectedNode.full view)|apply eq_reflexivity].
Qed.
Print Assumptions compare.
