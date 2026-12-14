(** Compare the full wires of two independently chosen typings. Their
    classifiers may differ. The comparison digit is obtained from the
    trace using the heights of the two actual source certificates. *)
From Stdlib Require Import List.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptPassSize Require PhaseDigit.
From ManuscriptComparisonCases Require Comparison PairLevel MeasuredPair.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticAdditionOrder
 ArithmeticTypedSourceTreeViews ArithmeticCallArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation rn := rename_term.
Record trace G e tags := Trace {
 entry:derives G(TraceEntry.entry e);
 space:derives G(TraceEntry.comparison_room e);
 tagger:derives G(SubjectTags.model(Storage.ceiling(e 0))tags)
}.
Record occurrence G (e:env) tags d C s x := Occurrence {
 proof:term; classifier:term; marks:term; height:term;
 original:derives G(row(e 0)(e 1)Tree[proof;tj d C s classifier]);
 tagged:derives G(SubjectTags.row(Storage.ceiling(e 0))tags proof x marks);
 measured:derives G(Depth.tree(e 18)(e 19)proof height);
 paid:derives G(Le height(e 8))
}.
Definition from_formation G (e:env) tags d C s a p x l g h
 (formed:derives G(Faithful.formed(e 0)(e 1)tags d C s a p x l g))
 (measured:derives G(Depth.tree(e 18)(e 19)p h))(paid:derives G(Le h(e 8))):
 occurrence G e tags d C s x :=
 Occurrence _ _ _ _ _ _ _ p (unary TSort a) l h (and_left _ _ _ formed)
 (and_left _ _ _(and_right _ _ _(and_right _ _ _ formed))) measured paid.

Theorem wires G e tags d C s x y n (env:trace G e tags)
 (depth:derives G(row(e 0)(e 1)Natural[d;n]))
 (left:occurrence G e tags d C s x)(right:occurrence G e tags d C s y):
 derives G(Eq x y).
Proof.
 destruct env as [start capacity model].
 destruct left as [p T l h tr1 tag1 hp ph],right as [q U m k tr2 tag2 hq qh].
 pose(fixed:=and_left _ _ _(and_right _ _ _ start)).
 assert(md:derives G(PairLevel.resources e tags))by exact(and_intro _ _ _ fixed(and_intro _ _ _ model capacity)).
 pose(frame:=and_left _ _ _ start).
 pose proof(PhaseDigit.comparison_fits _ _ _ _ _ _ _ _ _ _ _ _ _ (Add h k)frame
   (ArithmeticAdditionOrder.monotone _ _ _ _ _ ph qh))as fee.
 change(derives G(Le(Conversion.index e(Add h k))(e 11)))in fee.
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ (Conversion.index e(Add h k)) _
   (Resources.tower _ _ fixed)fee);intros J f z move cost pos.
 pose proof(move _ md)as bank;rewrite PairLevel.resources_ren in bank.
 pose proof(move _ fee)as span;cbn [rename_formula]in span;rewrite Conversion.index_ren in span,pos.
 pose proof(move _ hp)as p1;pose proof(move _ hq)as p2;unfold Depth.tree in p1,p2;rewrite DepthView.row_ren in p1,p2.
 pose proof(move _ depth)as dn;rewrite fact_rename in dn.
 pose(t1:=MeasuredPair.original_move _ _ _ _ _ _ _ _ _ move tr1).
 pose(t2:=MeasuredPair.original_move _ _ _ _ _ _ _ _ _ move tr2).
 pose(s1:=MeasuredPair.tag_move _ _ _ _ _ _ _ _ move tag1).
 pose(s2:=MeasuredPair.tag_move _ _ _ _ _ _ _ _ move tag2).
 pose(same:=Comparison.from_trees J(act f e)(rn f tags)(rn f h)(rn f k)z(rn f p)(rn f q)
  (rn f d)(rn f C)(rn f s)(rn f T)(rn f U)(rn f x)(rn f l)(rn f y)(rn f m)(rn f n)
  bank span cost pos p1 p2 t1 t2 dn s1 s2).
 exact(and_left _ _ _ same).
Qed.
Print Assumptions wires.
