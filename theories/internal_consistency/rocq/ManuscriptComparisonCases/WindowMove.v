(** The two source-site tables and the tagged subject graph follow the
    caller through each existential opened by the physical case split. *)
From Stdlib Require Import List.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptGeneratedComparison Require SetupQuery CommonSlot.
From ManuscriptHeightSchedule Require ChildSlot.
From ManuscriptHeightComparison Require History.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptHeightEquality Require Resources.
From ManuscriptUntaggedEquality Require Occurrence OccurrenceRows PhysicalPremise PriorOccurrence.
From ManuscriptSourceCoherence Require UntaggedRows.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBoundedDigitSubstitution.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn:=rename_term.
Local Abbreviation q:=SetupQuery.query.
Lemma query_ren e tags f i:act f(q e tags)i=q(act f e)(rn f tags)i.
Proof.
 destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try reflexivity.
 - destruct i as [|[|[|[|[|[|i]]]]]];try reflexivity. destruct i;reflexivity.
Qed.
Lemma prior_ext (e d:nat->term) V H r (ext:forall i,e i=d i):ManuscriptHeightComparison.History.prior e V H r=ManuscriptHeightComparison.History.prior d V H r.
Proof.
 unfold ManuscriptHeightComparison.History.prior,ManuscriptHeightComparison.History.property;f_equal;apply ManuscriptHeightComparison.History.level_ext;intro i;unfold act;rewrite ext;reflexivity.
Qed.
Lemma prior_ren e tags r f:
 rename_formula f(ManuscriptHeightComparison.History.prior(q e tags)(e 18)(e 19)r)=
 ManuscriptHeightComparison.History.prior(q(act f e)(rn f tags))(rn f(e 18))(rn f(e 19))(rn f r).
Proof. rewrite ManuscriptHeightComparison.History.prior_ren;apply prior_ext,query_ren. Qed.
Lemma start_ren e tags r f:rn f(CommonSlot.start(q e tags)r)=CommonSlot.start(q(act f e)(rn f tags))(rn f r).
Proof. unfold CommonSlot.start;rewrite ChildSlot.slot_ren, <- (query_ren e tags f 4);reflexivity. Qed.
Lemma mark_ren e tags r z f:rename_formula f(CommonSlot.mark(q e tags)r z)=
 CommonSlot.mark(q(act f e)(rn f tags))(rn f r)(rn f z).
Proof. unfold CommonSlot.mark;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,start_ren;reflexivity. Qed.
Lemma output_ren e z n T U x y f:
 rename_formula f(ComparisonQuery.output(Occurrence.sites e)z n T U x y)=
 ComparisonQuery.output(Occurrence.sites(act f e))(rn f z)(rn f n)(rn f T)(rn f U)(rn f x)(rn f y).
Proof. unfold ComparisonQuery.output;cbn[rename_formula];f_equal;exact(PhysicalPremise.packet_ren e z n T U f). Qed.
Lemma move G J f e tags h k z parent (m:mv G J f)(win:CaseContext.window G e tags h k z parent):
 CaseContext.window J(act f e)(rn f tags)(rn f h)(rn f k)(rn f z)(rn f parent).
Proof.
 destruct win as [md rw sw fits digit pay ih]. constructor.
 - rewrite <-Resources.data_ren;exact(m _ md).
 - pose proof(m _ rw)as B;cbn[rename_formula]in B;rewrite ArithmeticTermTowerBounds.iterate_rename in B;exact B.
 - pose proof(m _ sw)as B;cbn[rename_formula]in B;rewrite ArithmeticTermTowerBounds.iterate_rename in B;exact B.
 - pose proof(m _ fits)as B;cbn[rename_formula]in B;rewrite start_ren in B;exact B.
 - pose proof(m _ digit)as B;rewrite mark_ren in B;exact B.
 - pose proof(m _ pay)as B;cbn[rename_formula]in B;rewrite ArithmeticTermTowerBounds.iterate_rename in B;exact B.
 - pose proof(m _ ih)as B;rewrite prior_ren in B;exact B.
Qed.
