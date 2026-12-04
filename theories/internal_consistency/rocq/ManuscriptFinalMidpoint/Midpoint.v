(** The right side of the first physical equality costs at most that child's
    key. Its typing and height can be copied into the existing trace. *)
From Stdlib Require Import List Lia.
From SourceInduction Require PacketSchedule.
From ManuscriptWholeSourceWalk Require Occurrence.
From ManuscriptMeasuredProductRule Require Endpoint.
From ManuscriptLambdaFinish Require Endpoint.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptAnnotatedHandlers Require Slot.
From ManuscriptFinalSort Require Universe.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptMeasuredRules Require Classifier.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Formation Resources.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagInduction TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticDomainSyntax ArithmeticCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Definition measured(e:env)p d C s T:=MeasuredRow.pack(t e 0)(t e 1)(t e 18)(t e 19)(tj d C s T)p.
Theorem from_packet G e p d C l s T (w:Fold.world G e)(row:derives G(rr(e 0)(e 1)Tree[p;ej d C l s T]))
 (known:derives G(PacketSchedule.packet Classifier.joint(t e 0)p(ej d C l s T))):
 derives G(measured e p d C s T).
Proof.
 pose(entry:=Agreement.entry _ _ _(Fold.trace _ _ w)).
 pose(inc:=Formation.original_width _ _ _ (and_left _ _ _ entry)(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
 rewrite (Fold.source_width _ _ w),(Fold.source_table _ _ w) in row.
 rewrite Classifier.components in known.
 exact(Universe.on_trace _ _ _ _ entry(and_right _ _ _(Joint.read _ _ _ _ _ _ _ _ _ _ inc row(and_left _ _ _ known)))).
Qed.
Theorem physical G e p d C l s T(w:Fold.world G e)(row:derives G(rr(e 0)(e 1)Tree[p;ej d C l s T]))
 (phys:derives G(PhysicalOccurrence.occurs(t e 20)(t e 8)p)):derives G(measured e p d C s T).
Proof.
 apply(from_packet _ _ _ _ _ _ _ _ w row).
 rewrite (Fold.source_width _ _ w),(Fold.source_table _ _ w) in row.
 exact(Occurrence.at_occurrence ManuscriptMeasuredProductRule.Endpoint.at_rule ManuscriptLambdaFinish.Endpoint.lambda
  _ _ _ _ (Agreement.entry _ _ _(Fold.trace _ _ w))row phys).
Qed.

Definition use G e p d C s T Z:=forall J f,mv G J f->forall x
 (o:Agreement.occurrence J(t(act f e))(rn f(e 2))(rn f d)(rn f C)(rn f s)x),
 derives J(Eq(Agreement.classifier _ _ _ _ _ _ _ o)(rn f T))->
 derives J(Le(Agreement.height _ _ _ _ _ _ _ o)(rn f p))->derives J(rename_formula f Z).
Theorem tagged G e p d C s T Z (w:Fold.world G e)(bound:derives G(Le p(t e 8)))
 (rows:derives G(measured e p d C s T))(go:use G e p d C s T Z):derives G Z.
Proof.
 pose(trace:=Fold.trace _ _ w).
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ rows);intros J f key h m tree dim paid.
 pose(w':=Fold.move _ _ _ _ m w). pose(trace':=Fold.trace _ _ w').
 rewrite ArithmeticTypedSourceTreeViews.tj_rename in tree.
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ trace')))).
 pose(tags:=TagInduction.typing _ _ _ _ _ _ _ _ _ raw(Agreement.tagger _ _ _ trace')tree).
 eapply(TagPackets.open_packet _ _ _ _ _ tags);intros I g move x l ready.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun i=>g(f i)).
 assert(moves:mv G I fg).
 { intros A H;pose proof(move _ (m _ H))as V;rewrite ArithmeticDomainSyntax.rename_formula_comp in V;exact V. }
 pose proof(move _ tree)as tr;rewrite fact_rename in tr;cbn [map]in tr;rewrite ArithmeticTypedSourceTreeViews.tj_rename in tr.
 pose proof(move _ dim)as dp;unfold Depth.tree in dp;rewrite DepthView.row_ren in dp.
 pose proof(move _ paid)as clock;cbn [rename_formula] in clock;rewrite ArithmeticEquality.rename_term_comp in clock.
 pose proof(move _ (m _ bound))as cap;cbn [rename_formula]in cap;repeat rewrite (ArithmeticEquality.rename_term_comp _ g f) in cap.
 destruct ready as [tag _ _].
 unfold Query.trace,act in tr,dp,tag.
 cbn [rename_term] in tr.
 repeat rewrite (ArithmeticEquality.rename_term_comp _ g f) in tr.
 repeat rewrite (ArithmeticEquality.rename_term_comp _ g f) in dp.
 repeat rewrite (ArithmeticEquality.rename_term_comp _ g f) in tag.
 pose(o:=Agreement.Occurrence I(t(act fg e))(rn fg(e 2))(rn fg d)(rn fg C)(rn fg s)x
   (rn g key)(rn fg T)l(rn g h) tr tag dp(transitive _ _ _ _ clock cap)).
 exact(go I fg moves x o(eq_reflexivity _ _)clock).
Qed.
Print Assumptions physical.
Print Assumptions tagged.
