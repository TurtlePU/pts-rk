(** Compare actual original proofs at their measured comparison digit.
    The public conclusions do not mention either local tagger wire. *)
From Stdlib Require Import Lists.List.
From ManuscriptShiftComparison Require Recorded.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptHeightEquality Require Resources.
From ManuscriptComparisonCases Require Comparison PairLevel MeasuredPair.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptPassSize Require PhaseDigit.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptUntaggedEquality Require Occurrence StagePacket PriorOccurrence PhysicalPremise.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticBoundedDigitSubstitution ArithmeticSourceModelWitnesses ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation row e op xs := (fact (e 1) (Succ(e 0)) op xs).
Local Abbreviation sort := (unary TSort).
Definition family (e:env) n T U := StagePacket.packet (Occurrence.sites e) (e 12) n T U.
Lemma family_ren e n T U f:rename_formula f(family e n T U)=family(act f e)(rn f n)(rn f T)(rn f U).
Proof. exact(PhysicalPremise.packet_ren e (e 12) n T U f). Qed.

Theorem classifiers G e tags d C s n T U (tr:Agreement.trace G e tags)
 (num:derives G(row e Natural[d;n]))(a:Recorded.measured G e d C s T)(b:Recorded.measured G e d C s U):
 derives G(family e n T U).
Proof.
 pose(env:=Recorded.resources _ _ _ tr).
 pose proof(PhaseDigit.comparison_fits _ _ _ _ _ _ _ _ _ _ _ _ _ (Add(Recorded.height a)(Recorded.height b))
   (and_left _ _ _(Agreement.entry _ _ _ tr))(ArithmeticAdditionOrder.monotone _ _ _ _ _ (Recorded.paid a)(Recorded.paid b))) as span.
 change(derives G(Le(Conversion.index e(Add(Recorded.height a)(Recorded.height b)))(e 11)))in span.
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ (Resources.tower _ _ env)span);intros J f z mf bound pos.
 rewrite family_ren. pose(tr':=Recorded.trace_move _ _ _ _ _ mf tr).
 pose(a':=Recorded.move _ _ _ _ _ _ _ _ mf a);pose(b':=Recorded.move _ _ _ _ _ _ _ _ mf b).
 eapply(Recorded.both _ _ _ _ _ _ _ _ _ tr' a' b');intros I g mg x l y m A B.
 rewrite family_ren. pose(tr'':=Recorded.trace_move _ _ _ _ _ mg tr').
 pose(a'':=Recorded.move _ _ _ _ _ _ _ _ mg a');pose(b'':=Recorded.move _ _ _ _ _ _ _ _ mg b').
 pose(e':=act g(act f e)).
 assert(md:derives I(PairLevel.resources e'(rn g(rn f tags))))by
   exact(and_intro _ _ _ (Recorded.resources _ _ _ tr'')(and_intro _ _ _ (Agreement.tagger _ _ _ tr'')(Agreement.space _ _ _ tr''))).
 pose proof(mg _ (mf _ span))as fee;cbn [rename_formula]in fee;rewrite !Conversion.index_ren in fee.
 pose proof(mg _ pos)as dig;rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,!Conversion.index_ren in dig.
 pose proof(mg _ (mf _ num))as dep;rewrite !fact_rename in dep.
 pose(cmp:=Comparison.from_trees I e'(rn g(rn f tags))(Recorded.height a'')(Recorded.height b'')(rn g z)
   (Recorded.key a'')(Recorded.key b'') _ _ _ _ _ x l y m _ md fee (mg _ bound)dig
   (Recorded.depth a'')(Recorded.depth b'')(Recorded.tree a'')(Recorded.tree b'')dep
   (and_left _ _ _ A)(and_left _ _ _ B)).
 exact(PriorOccurrence.widen _ _ _ _ _ _ _ (and_right _ _ _ cmp)(mg _ bound)).
Qed.

Theorem ranks G e tags d C s n u v g j (tr:Agreement.trace G e tags)
 (num:derives G(row e Natural[d;n]))
 (a:Recorded.measured G e d C s(sort u))(b:Recorded.measured G e d C s(sort v))
 (na:derives G(row e Natural[u;g]))(nb:derives G(row e Natural[v;j])):
 derives G(And(Eq u v)(Eq g j)).
Proof.
 eapply(Recorded.both _ _ _ _ _ _ _ _ _ tr a b);intros J f mf x l y m A B.
 pose(tr':=Recorded.trace_move _ _ _ _ _ mf tr).
 pose(a':=Recorded.move _ _ _ _ _ _ _ _ mf a);pose(b':=Recorded.move _ _ _ _ _ _ _ _ mf b).
 pose proof(Recorded.tree a')as ta;pose proof(Recorded.tree b')as tb;try rewrite ArithmeticArgumentPruning.unary_rename in ta;try rewrite ArithmeticArgumentPruning.unary_rename in tb.
 pose proof(mf _ num)as dn;pose proof(mf _ na)as ga;pose proof(mf _ nb)as gb;rewrite fact_rename in dn,ga,gb.
 exact(and_right _ _ _(Choice.agreement _ _ _ _ _ _ _ _ _ _ _ _ x l y m _ _ _
   (Agreement.entry _ _ _ tr')(Agreement.space _ _ _ tr')(Agreement.tagger _ _ _ tr')
   (Recorded.paid a')(Recorded.paid b')(Recorded.depth a')(Recorded.depth b')dn
   (and_intro _ _ _ ta(and_intro _ _ _ ga A))(and_intro _ _ _ tb(and_intro _ _ _ gb B)))).
Qed.
Print Assumptions classifiers.
Print Assumptions ranks.
