(** Principal binder cases of the measured comparison on the two selected rows. *)
From Stdlib Require Import List Lia.
From ManuscriptComparisonCases Require CaseContext FixedTables BinderReads.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptSourceStageTyping Require ProductPair ProductFormation AbstractionPair.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptFormationHeight Require Depth.
From ManuscriptHeightEquality Require Resources.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Local Arguments CaseContext.depth {G e tags p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.params {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.models {G e tags h k z parent}.
Local Arguments CaseContext.raw_room {G e tags h k z parent}.
Local Arguments CaseContext.six_room {G e tags h k z parent}.
Local Arguments CaseContext.payment {G e tags h k z parent}.
Local Abbreviation prod:=SubjectTags.product_case.
Local Abbreviation lam:=SubjectTags.lambda_case.
Lemma product_data G e tags p d C s T x l a t (v:CaseContext.site G e tags p d C s T x l prod a t):
 derives G(Eq(TypingProgram.prod(a 6)(a 7)(t 9)(t 11))x).
Proof.
 eapply ArithmeticEquality.transitivity;[|exact(SelectedNode.full v)]. apply ProductPair.full;
 first [exact(symmetry _ _ _ (SelectedNode.params v 4 ltac:(cbn;lia)))|
 exact(symmetry _ _ _ (SelectedNode.params v 5 ltac:(cbn;lia)))|apply eq_reflexivity].
Qed.
Lemma product_children G e tags p d C s T x l a t (v:CaseContext.site G e tags p d C s T x l prod a t):
 derives G(ProductFormation.children(e 0)(e 1)a(t 7)(t 8)).
Proof. exact(and_intro _ _ _ (SelectedNode.children v 0 ltac:(cbn;lia))(SelectedNode.children v 1 ltac:(cbn;lia))). Qed.
Section Pair.
Variables (G:list formula)(e:nat->term)(tags h k z parent p q d C s T U x l y b n:term)(a t a' t':nat->term).
Context (win:CaseContext.window G e tags h k z parent)(N:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (hp:derives G(Depth.tree(e 18)(e 19)p h))(hq:derives G(Depth.tree(e 18)(e 19)q k)).
Theorem products (L:CaseContext.site G e tags p d C s T x l prod a t)(R:CaseContext.site G e tags q d C s U y b prod a' t'):
 CaseContext.output G e parent n T U x y.
Proof.
 destruct(FixedTables.at_slot _ _ _ _ _ _ _ win)as [sites [W [R0 S]]].
 pose(old:=Resources.original _ _ (CaseContext.models win)).
 pose(sub:=fun body=>BinderReads.compare G e tags h k z parent p q d C s T U x l y b false body a t a' t' win hp hq L R).
 pose(P:=ProductFormation.from_children G(e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6)z(a 0)(a 2)a a'(t 7)(t 8)(t' 7)(t' 8)
  (t 9)(t' 9)(t 11)(t' 11)old(and_left _ _ _ sites)(CaseContext.raw_room win)(CaseContext.six_room win)W R0 S
  (CaseContext.number _ _ _ _ _ (SelectedNode.premises L))(SelectedNode.premises L)(SelectedNode.premises R)
  (product_children _ _ _ _ _ _ _ _ _ _ _ _ L)(product_children _ _ _ _ _ _ _ _ _ _ _ _ R)(sub false)(sub true)).
 exact(CaseContext.retarget _ _ _ _ _ _ _ _ _ _ _ _ _ _ (FixedTables.storage _ _ _(CaseContext.payment win))
  (CaseContext.depth L _ old N)(snd(snd(snd(CaseContext.fields L))))(snd(snd(snd(CaseContext.fields R))))
  (product_data _ _ _ _ _ _ _ _ _ _ _ _ L)(product_data _ _ _ _ _ _ _ _ _ _ _ _ R)P).
Qed.
Theorem abstractions (L:CaseContext.site G e tags p d C s T x l lam a t)(R:CaseContext.site G e tags q d C s U y b lam a' t'):
 CaseContext.output G e parent n T U x y.
Proof.
 destruct(FixedTables.at_slot _ _ _ _ _ _ _ win)as [sites [W [R0 S]]].
 destruct(CaseContext.fields L)as [_ [_ [ls lt]]]. destruct(CaseContext.fields R)as [_ [_ [rs rt]]].
 pose(sub:=fun body=>BinderReads.compare G e tags h k z parent p q d C s T U x l y b true body a t a' t' win hp hq L R).
 pose(P:=AbstractionPair.from_children G e z(a 2)a a'(t 11)(t' 11)(t 13)(t' 13)sites W R0 S
  (ArithmeticEquality.transitivity _ _ _ _ ls(symmetry _ _ _ rs))(sub false)(sub true)).
 exact(CaseContext.retarget _ _ _ _ _ _ _ _ _ _ _ _ _ _ (transitive _ _ _ _ (AbstractionPair.fits G z)(CaseContext.payment win))
  (CaseContext.depth L _ (Resources.original _ _ (CaseContext.models win))N)lt rt(SelectedNode.full L)(SelectedNode.full R)P).
Qed.
End Pair.
Print Assumptions products.
Print Assumptions abstractions.
