(** Compare the chosen formation of a universe with the literal original
    universe rule in the same context. Its one premise is the original
    context proof, whose height is charged to the source occurrence. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTypingCases Require Universes.
From ManuscriptFormationOperator Require Side Carriers.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptHeightEquality Require TraceEntry Formation Resources.
From ManuscriptArithmeticElaboration Require SortOccurrence.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets SubjectTags.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptMeasuredBottom Require Canonical.
From ManuscriptProbeEntry Require ProbeRaw.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma lower G (e:env)(entry:derives G(TraceEntry.entry e)):le G(it 2442(e 20))(e 0).
Proof.
 pose(F:=and_left _ _ _ entry).
 eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F)))))|].
 exact(Formation.reserve G(TraceEntry.initial e)(e 0)2442 3 ltac:(lia) ltac:(lia) F
   (and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
Qed.
Lemma on_trace G (e:env) j c (entry:derives G(TraceEntry.entry e))(saved:derives G(Side.saved(e 0)j c)):
 derives G(MeasuredRow.pack(e 0)(e 1)(e 18)(e 19)j c).
Proof.
 pose(banks:=and_left _ _ _(and_right _ _ _ entry)).
 pose(raw:=Resources.original _ _ banks). pose(dep:=Resources.depth _ _ banks).
 assert(grow:le G(e 0)(e 18))by(eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|do 7 eapply and_right;exact entry]).
 eapply(Side.open_frame _ _ _ _ _ saved);intros J f mf inner fee rows;rewrite MeasuredRow.ren.
 pose(small:=ArithmeticScopeCarrier.carrier_bound _ _ _ fee).
 eapply(Side.read _ _ _ _ _ rows);intros I g mg a fits got;rewrite MeasuredRow.ren.
 pose proof(mg _ (mf _ raw))as dst;rewrite !model_rename in dst.
 pose proof(mg _ (mf _ dep))as dim;rewrite !Depth.model_ren in dim.
 apply(Carriers.pack _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ got)dst(and_left _ _ _(and_right _ _ _ got))dim).
 - exact(transitive _ _ _ _ (fits 0 ltac:(lia))(mg _ small)).
 - exact(transitive _ _ _ _ (fits 2 ltac:(lia))(mg _ (transitive _ _ _ _ small(mf _ grow)))).
 - exact(and_right _ _ _(and_right _ _ _ got)).
Qed.
Theorem canonical G (e:env) d C n u i p
 (entry:derives G(TraceEntry.entry e))
 (depth:derives G(row(e 20)(e 21)Natural[d;n]))
 (context:derives G(row(e 20)(e 21)Context[n;C]))
 (number:(derives G(row(e 20)(e 21)Natural[u;i])+((u=nc 0)*(i=Zero)))%type)
 (old:derives G(row(e 20)(e 21)Tree[p;cj d C]))(paid:le G(Succ p)(e 8)):
 derives G(MeasuredRow.pack(e 0)(e 1)(e 18)(e 19)(tj d C(U u)(U(nc 0)))(e 8)).
Proof.
 pose(F:=and_left _ _ _ entry).
 exact(on_trace _ _ _ _ entry(Universes.save G(e 20)(e 21)(e 20)(e 0)d C n u i p(e 8)
  (and_left _ _ _ F)(reflexive _ _)(lower _ _ entry)depth context number old paid
  (Payment.within _ _ _ _ _ 0(and_right _ _ _(and_left _ _ _(and_right _ _ _ F)))))).
Qed.
Lemma compare G (e:env) tags d C u g x n (world:Agreement.trace G e tags)
 (depth:derives G(row(e 0)(e 1)Natural[d;n]))
 (chosen:FormationChoice.selected G e tags d C(U u)x g)
 (packet:derives G(MeasuredRow.pack(e 0)(e 1)(e 18)(e 19)(tj d C(U u)(U(nc 0)))(e 8))):
 derives G(And(Eq x(U u))(Eq g Zero)).
Proof.
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ packet);intros J f p h m tree dim paid.
 pose proof(m _ (Agreement.entry _ _ _ world))as start;rewrite TraceEntry.entry_ren in start.
 pose proof(m _ (Agreement.space _ _ _ world))as space;rewrite TraceEntry.comparison_room_ren in space.
 pose proof(m _ (Agreement.tagger _ _ _ world))as tags';rewrite TagInductionRules.model_ren in tags'.
 pose(world':=Agreement.Trace _ (act f e)(rn f tags)start space tags').
 pose(entry:=Agreement.entry _ _ _ world').
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry))).
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename in tree.
 pose(canon:=SortOccurrence.from_tree _ _ _ _ _ _ _ _ _ raw(Agreement.tagger _ _ _ world')tree).
 pose(zero_row:=and_left _ _ _(ProbeRaw.construct _ _ _ raw
   (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)(Canonical.width _ _ entry)))).
 pose(second:=FormationChoice.Select J(act f e)(rn f tags)(rn f d)(rn f C)(U(rn f u))(U(rn f u))Zero
  p(nc 0)SubjectTags.zero_sort h(and_intro _ _ _ tree(and_intro _ _ _ zero_row(and_left _ _ _ canon)))dim paid).
 destruct chosen as [q a l k has old fee].
 pose proof(m _ has)as has';rewrite Choice.formed_ren,ArithmeticArgumentPruning.unary_rename in has'.
 pose proof(m _ old)as dep;unfold Depth.tree in dep;rewrite DepthView.row_ren in dep.
 pose(first:=FormationChoice.Select J(act f e)(rn f tags)(rn f d)(rn f C)(U(rn f u))(rn f x)(rn f g)
   (rn f q)(rn f a)(rn f l)(rn f k)has' dep(m _ fee)).
 pose proof(m _ depth)as dn;rewrite fact_rename in dn.
 cbn[rename_formula rename_term];rewrite ArithmeticArgumentPruning.unary_rename.
 exact(FormationChoice.compare _ _ _ _ _ _ _ _ _ _ _ world' dn first second).
Qed.
Print Assumptions canonical.
Print Assumptions compare.
