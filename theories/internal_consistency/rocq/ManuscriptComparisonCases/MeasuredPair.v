(** The complete physical case split for a common-context comparison.
    Its sole recursive input is the strict prefix at the sum of heights. *)
From Stdlib Require Import List.
From ManuscriptComparisonCases Require CaseContext LeafSelected ApplicationSelected BinderSelected ConversionSelected WindowMove.
From ManuscriptComparisonNodes Require PairDispatch SelectedNode.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTypedSourceTreeViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation row e p d C s T:= (fact(e 1)(Succ(e 0))Tree[p;tj d C s T]).
Local Abbreviation tag e H p x l:=(SubjectTags.row(Storage.ceiling(e 0))H p x l).
Section Cases.
Variables (G:list formula)(e:nat->term)(H h k z parent p q d C s T U x l y b n:term).
Context (win:CaseContext.window G e H h k z parent)(N:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (hp:derives G(Depth.tree(e 18)(e 19)p h))(hq:derives G(Depth.tree(e 18)(e 19)q k))
 (lp:derives G(row e p d C s T))(rp:derives G(row e q d C s U))
 (lx:derives G(tag e H p x l))(ry:derives G(tag e H q y b)).
Lemma selected i j a t a' t' (ok:PairDispatch.allowed i j)
 (L:CaseContext.site G e H p d C s T x l i a t)(R:CaseContext.site G e H q d C s U y b j a' t'):
 CaseContext.output G e parent n T U x y.
Proof.
 destruct i,j;first[
 exact(ConversionSelected.compare G true e H h k z parent p q d C s T U x l y b n a t win N hp hq L rp ry)|
 exact(ConversionSelected.compare G false e H k h z parent q p d C s U T y b x l n a' t' win N hq hp R lp lx)|
 exact(LeafSelected.compare G e H h k z parent p q d C s T U x l y b n false a t a' t' win L R)|
 exact(LeafSelected.compare G e H h k z parent p q d C s T U x l y b n true a t a' t' win L R)|
 exact(BinderSelected.products G e H h k z parent p q d C s T U x l y b n a t a' t' win N hp hq L R)|
 exact(BinderSelected.abstractions G e H h k z parent p q d C s T U x l y b n a t a' t' win N hp hq L R)|
 exact(ApplicationSelected.compare G e H h k z parent p q d C s T U x l y b n a t a' t' win N hp hq L R)|
 exfalso;destruct ok as [bad|[bad|bad]];discriminate].
Qed.
End Cases.
Lemma original_move G J f e p d C s T (m:mv G J f)(v:derives G(row e p d C s T)):
 derives J(row(act f e)(rn f p)(rn f d)(rn f C)(rn f s)(rn f T)).
Proof. pose proof(m _ v)as A;rewrite fact_rename in A;cbn[map]in A;rewrite ArithmeticTypedSourceTreeViews.tj_rename in A;exact A. Qed.
Lemma tag_move G J f e H p x l (m:mv G J f)(v:derives G(tag e H p x l)):
 derives J(tag(act f e)(rn f H)(rn f p)(rn f x)(rn f l)).
Proof. pose proof(m _ v)as A;unfold SubjectTags.row in A;rewrite fact_rename in A;cbn[map]in A;rewrite ?TagPackets.ceiling_ren in A;exact A. Qed.
Theorem compare G e H h k z parent p q d C s T U x l y b n
 (win:CaseContext.window G e H h k z parent)(tagger:derives G(SubjectTags.model(Storage.ceiling(e 0))H))
 (N:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (hp:derives G(Depth.tree(e 18)(e 19)p h))(hq:derives G(Depth.tree(e 18)(e 19)q k))
 (lp:derives G(row e p d C s T))(rp:derives G(row e q d C s U))
 (lx:derives G(tag e H p x l))(ry:derives G(tag e H q y b)):
 CaseContext.output G e parent n T U x y.
Proof.
 eapply(PairDispatch.inspect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  (Resources.original _ _(CaseContext.models _ _ _ _ _ _ _ win))tagger lp rp lx ry).
 intros J f i j a t a' t' m ok L R;rewrite WindowMove.output_ren.
 pose proof(m _ N)as N';rewrite fact_rename in N'.
 pose proof(m _ hp)as P;pose proof(m _ hq)as Q;unfold Depth.tree in P,Q;rewrite DepthView.row_ren in P,Q.
 rewrite TagPackets.ceiling_ren in L,R.
 exact(selected J(act f e)(rn f H)(rn f h)(rn f k)(rn f z)(rn f parent)(rn f p)(rn f q)(rn f d)(rn f C)(rn f s)
  (rn f T)(rn f U)(rn f x)(rn f l)(rn f y)(rn f b)(rn f n)(WindowMove.move _ _ _ _ _ _ _ _ _ m win)N' P Q
  (original_move _ _ _ _ _ _ _ _ _ m lp)(original_move _ _ _ _ _ _ _ _ _ m rp)
  (tag_move _ _ _ _ _ _ _ _ m lx)(tag_move _ _ _ _ _ _ _ _ m ry)i j a t a' t' ok L R).
Qed.
Print Assumptions compare.
