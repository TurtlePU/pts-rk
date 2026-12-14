(** The small checker and the source tagger name the same original proof
    at register 8. The comparison and writer both use the opened formation. *)
From Stdlib Require Import List.
From ManuscriptWholeRoot Require Writer.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptSourceExit Require RootRows.
From ManuscriptFormationOffer Require Measured.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptChosenClassifier Require Bottom Choice.
From ManuscriptFormationJoin Require TraceEndpoint.
From ManuscriptMeasuredBottom Require Tagged Canonical.
From ManuscriptBottomFormation Require Classifier.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets Storage SubjectTags.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptSourceSix Require SignedGraft.
From ManuscriptArithmeticTyping Require HeadFacts.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedClauseSyntax ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation empty:=HeadFacts.empty.
Local Abbreviation bottom:=ArithmeticTypedSourceTreeViews.bottom_type.
Definition target (e:env) tags:=Trace.target e tags(nc 0)empty bottom(e 8).
Lemma original G e (entry:derives G(TraceEntry.entry e)):derives G(Writer.original e(e 8)(e 9)bottom).
Proof. exact(and_right _ _ _(and_left _ _ _(and_right _ _ _(and_left _ _ _ entry)))). Qed.
Lemma occurs G e:derives G(Writer.position e(e 8)).
Proof. apply PhysicalOccurrence.root. Qed.
Lemma move_pair G J f e tags (m:mv G J f)
 (entry:derives J(TraceEntry.entry(act f e)))(pair:derives G(Tagged.pair e tags)):
 derives J(Tagged.pair(act f e)(rn f tags)).
Proof.
 pose proof(m _ (and_left _ _ _ pair))as tagger;rewrite TagInductionRules.model_ren in tagger.
 pose proof(m _ (and_left _ _ _(and_right _ _ _ pair)))as subject;rewrite TagPackets.packet_ren in subject.
 apply and_intro;[exact tagger|];apply and_intro;[exact subject|].
 exact(Canonical.from_entry J(act f e)(rn f tags)entry tagger).
Qed.
Lemma evidence_ren e tags z H K f:rename_formula f(TraceEndpoint.evidence e tags z H K)=
 TraceEndpoint.evidence(act f e)(rn f tags)(rn f z)(rn f H)(rn f K).
Proof.
 unfold TraceEndpoint.evidence;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn [rename_formula].
 rewrite TagPackets.formula_ren,SignedGraft.pair_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity.
Qed.
Lemma selected_ren e tags c T v f:rename_formula f(Writer.selected e tags c T v)=
 Writer.selected(act f e)(rn f tags)(rn f c)(rn f T)(act f v).
Proof. unfold Writer.selected,Measured.data;cbn [rename_formula];rewrite Choice.formed_ren;unfold Depth.tree;rewrite DepthView.row_ren;reflexivity. Qed.

Theorem from_choice (write:Writer.at_occurrence) G e tags z R H K s l v
 (world:Writer.models G e tags z R H K)(pair:derives G(Tagged.pair e tags))
 (wire:derives G(TagPackets.ready_formula(e 0)tags(e 8)s l))
 (chosen:derives G(Writer.selected e tags(e 8)bottom v)):
 derives G(TraceEndpoint.evidence e tags z H K).
Proof.
 pose(entry:=Writer.entry _ _ _ _ _ _ _ world).
 pose(certificate:=write G e tags z R H K(e 8)(e 9)bottom s l v world(original G e entry)(occurs G e)wire chosen).
 eapply(Writer.read _ _ _ _ _ _ _ _ _ certificate);intros J f m cert paired;rewrite evidence_ren.
 pose proof(m _ wire)as subject;rewrite TagPackets.formula_ren in subject.
 pose proof(m _ chosen)as selected;rewrite selected_ren in selected.
 pose(w:=Writer.move _ _ _ _ _ _ _ _ _ m world).
 pose(fixed:=move_pair _ _ _ _ _ m (Writer.entry _ _ _ _ _ _ _ w)pair).
 exact(Bottom.from_formation J(act f e)(rn f tags)(rn f z)(rn f H)(rn f K)(rn f(v 1))(rn f(v 5))
  (rn f(v 0))(rn f(v 2))(rn f(v 3))(rn f(v 4))cert(rn f s)(rn f l)
  (Writer.entry _ _ _ _ _ _ _ w)(Writer.room _ _ _ _ _ _ _ w)fixed
  (and_left _ _ _(and_right _ _ _ selected))(and_right _ _ _(and_right _ _ _ selected))(and_left _ _ _ selected)subject paired).
Qed.

Theorem from_measured (write:Writer.at_occurrence) G e tags z R H K
 (world:Writer.models G e tags z R H K)(pair:derives G(Tagged.pair e tags))
 (formation:derives G(Measured.result(target e tags))):
 derives G(TraceEndpoint.evidence e tags z H K).
Proof.
 pose(subject:=and_left _ _ _(and_right _ _ _ pair)).
 eapply(TagPackets.open_packet _ _ _ _ _ subject);intros J f m s l tag;rewrite evidence_ren.
 pose(w:=Writer.move _ _ _ _ _ _ _ _ _ m world).
 pose(fixed:=move_pair _ _ _ _ _ m (Writer.entry _ _ _ _ _ _ _ w)pair).
 pose proof(m _ formation)as formed;rewrite Measured.moved in formed.
 destruct tag as [row sfit lfit].
 pose(wire:=and_intro _ _ _ row(and_intro _ _ _ sfit lfit)).
 eapply(ManuscriptFormationOffer.Measured.read _ _ _ formed);intros I g move v chosen;rewrite evidence_ren.
 pose proof(move _ wire)as src;change(derives I(rename_formula g(TagPackets.ready_formula
   (rn f(e 0))(rn f tags)(rn f(e 8))s l)))in src;rewrite TagPackets.formula_ren in src.
 pose(ww:=Writer.move _ _ _ _ _ _ _ _ _ move w).
 pose(selection:=move_pair _ _ _ _ _ move (Writer.entry _ _ _ _ _ _ _ ww)fixed).
 exact(from_choice write I _ _ _ _ _ _ _ _ v(Writer.move _ _ _ _ _ _ _ _ _ move w)selection src chosen).
Qed.
Print Assumptions from_measured.
