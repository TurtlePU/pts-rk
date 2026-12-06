(** Equal-context coherence for arbitrary physical proof codes in the
    original checker. Only their measured heights enter the schedule. *)
From Stdlib Require Import List.
From ManuscriptComparisonCases Require CaseContext WindowMove RangeHistory PairLevel.
From ManuscriptGeneratedComparison Require SetupQuery Conversion.
From ManuscriptHeightComparison Require History DepthQuery.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptPassSize Require PhaseDigit.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation q:=SetupQuery.query.
Theorem induction G e tags top (md:derives G(PairLevel.resources e tags))
 (extent:derives G(Le(Conversion.index e top)(e 11))):
 derives G(All(RangeHistory.guard(ManuscriptHeightComparison.History.property(q e tags)(e 18)(e 19))top)).
Proof.
 apply RangeHistory.through;intros J f r m inside earlier.
 pose proof(m _ md)as data;rewrite PairLevel.resources_ren in data.
 pose proof(m _ extent)as boundary;cbn[rename_formula]in boundary;rewrite Conversion.index_ren in boundary.
 pose(span:=transitive _ _ _ _ (PhaseDigit.ordered J _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ inside))boundary).
 erewrite (ManuscriptHeightComparison.History.level_ext _ (q(act f e)(rn f tags)))by apply WindowMove.query_ren.
 erewrite (WindowMove.prior_ext _ (q(act f e)(rn f tags)))in earlier by apply WindowMove.query_ren.
 exact(PairLevel.at_rank _ _ _ _ data span earlier).
Qed.
Theorem from_trees G e tags h k parent p q0 d C s T U x l y b n
 (md:derives G(PairLevel.resources e tags))(span:derives G(Le(Conversion.index e(Add h k))(e 11)))
 (paid:derives G(Le parent(e 12)))(current:derives G(Conversion.target e(Add h k)parent))
 (hp:derives G(Depth.tree(e 18)(e 19)p h))(hq:derives G(Depth.tree(e 18)(e 19)q0 k))
 (left:derives G(fact(e 1)(Succ(e 0))Tree[p;tj d C s T]))(right:derives G(fact(e 1)(Succ(e 0))Tree[q0;tj d C s U]))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (ltag:derives G(SubjectTags.row(Storage.ceiling(e 0))tags p x l))
 (rtag:derives G(SubjectTags.row(Storage.ceiling(e 0))tags q0 y b)):
 CaseContext.output G e parent n T U x y.
Proof.
 pose(all:=induction _ _ _ _ md span).
 pose(level:=RangeHistory.read _ _ _ _ _ _ all(reflexive _ _)).
 exact(DepthQuery.read G(q e tags)(e 18)(e 19)h k p q0 d C s T U n x l y b parent
  level hp hq left right num ltag rtag paid current).
Qed.
Print Assumptions induction.
Print Assumptions from_trees.
