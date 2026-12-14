(** The genuine second child and original substitution of rule 6.
    Input equalities identify only the original context and source syntax. *)
From Stdlib Require Import List Lia.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptSourceStageTyping Require ApplicationPair.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionModelRecovery
 ArithmeticTypedSourceApplicationRules ArithmeticCallArguments ArithmeticEquality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Section Physical.
Context {G e H c d C s T x l a t}
 (node:CaseContext.site G e H c d C s T x l SubjectTags.application_case a t).
Lemma operand d' C' u h
 (dd:derives G(Eq(a 0)d'))(cc:derives G(Eq(a 1)C'))(uu:derives G(Eq(a 7)u))
 (height:derives G(Depth.tree(e 18)(e 19)(t 8)h))(paid:derives G(Le h(e 8))):
 Agreement.occurrence G e H d' C' u(t 11).
Proof.
 refine(Agreement.Occurrence _ _ _ _ _ _ _ (t 8)(a 4)(t 12)h _
  (SelectedNode.tag_rows node 1 _ eq_refl) height paid).
 eapply two_equal;[apply eq_reflexivity| |exact(SelectedNode.children node 1 ltac:(cbn;lia))].
 exact(ArithmeticTypedSourceApplicationRules.tj_equal _ _ _ _ _ _ _ _ _ dd cc uu(eq_reflexivity _ _)).
Qed.

Lemma result W R u b y (old:derives G(raw(e 0)(e 1)))(dst:derives G(raw W R))
 (uu:derives G(Eq(a 7)u))(bb:derives G(Eq(a 5)b))
 (cut:derives G(row W R Substitute[Zero;u;b;y])):derives G(Eq T y).
Proof.
 pose(facts:=ApplicationPair.inspect _ _ _ _(SelectedNode.premises node)).
 pose(edge:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ facts)))).
 pose(aligned:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _
   (eq_reflexivity _ _)uu bb(eq_reflexivity _ _)edge).
 pose(same:=ArithmeticSubstitutionModelRecovery.cross_unique _ _ _ _ _ _ _ _ _ _ old dst aligned cut).
 exact(ArithmeticEquality.transitivity _ _ _ _ (ArithmeticEquality.symmetry _ _ _ (snd(snd(snd(CaseContext.fields node)))))same).
Qed.
End Physical.

Lemma select_at G e tags d C s x j d' C' s' j'
 (point:FormationChoice.selected G e tags d C s x j)
 (dd:derives G(Eq d d'))(cc:derives G(Eq C C'))(term:derives G(Eq s s'))
 (grade:derives G(Eq j j')):FormationChoice.selected G e tags d' C' s' x j'.
Proof.
 destruct point as [p ac m h original measured paid].
 refine(FormationChoice.Select _ _ _ _ _ _ _ _ p ac m h _ measured paid).
 pose(rest:=and_right _ _ _ original).
 apply and_intro.
 - eapply two_equal;[apply eq_reflexivity| |exact(and_left _ _ _ original)].
   exact(ArithmeticTypedSourceApplicationRules.tj_equal _ _ _ _ _ _ _ _ _ dd cc term(eq_reflexivity _ _)).
 - apply and_intro;[|exact(and_right _ _ _ rest)].
   exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)grade(and_left _ _ _ rest)).
Qed.
Print Assumptions operand.
Print Assumptions result.
Print Assumptions select_at.
