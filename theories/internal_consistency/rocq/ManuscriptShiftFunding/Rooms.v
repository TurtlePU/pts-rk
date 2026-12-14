(** Components of the synchronized lookup bill, and their placement at an
    actual digit of the trace used by the two independent formations. *)
From SourceInduction Require SourceLengths.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticScopeCarrier ArithmeticBoundedDigits
 ArithmeticWorkerBodyEnvironment ArithmeticTowerFixedIteration.
From ManuscriptShiftFunding Require Price.
From ManuscriptShiftNodes Require Graph.
From ManuscriptShiftComparison Require Independent Offset.
From ManuscriptLookupPublish Require Cost.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptStandaloneWeak Require Input Site.
From ManuscriptFormationOperator Require Staged.
From ManuscriptFundedBoard Require Board.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptHeightEquality Require Formation TraceEntry.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation cap x:=(ArithmeticFiniteSetActions.capacity(Succ x)).
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation Q q V h:=(Board.Q(Cost.donor q V)h).
Local Abbreviation Ht q V h:=(Board.V(Cost.donor q V)h).

Record parts G q V h z := Parts {
 lookup:le G(Cost.bill q V h)z;
 graph:le G(Graph.bill(Cost.donor q V)(Q q V h))z;
 source_tags:le G(cap(Storage.ceiling(Cost.donor q V)))z;
 target_tags:le G(cap(Storage.ceiling(Q q V h)))z;
 shift:le G(Offset.bill q)z
}.
#[global] Arguments lookup {_ _ _ _ _} _.
#[global] Arguments graph {_ _ _ _ _} _.
#[global] Arguments source_tags {_ _ _ _ _} _.
#[global] Arguments target_tags {_ _ _ _ _} _.
#[global] Arguments shift {_ _ _ _ _} _.

Theorem split G q V h z (paid:le G(Price.bill q V h)z):parts G q V h z.
Proof.
 pose(left:=fun x y (p:le G(Add x y)z)=>transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G x y)p).
 pose(right:=fun x y (p:le G(Add x y)z)=>transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G x y)p).
 pose(services:=right _ _ paid). pose(taggers:=right _ _ services). pose(last:=right _ _ taggers).
 exact(Parts _ _ _ _ _ (left _ _ paid)(left _ _ services)(left _ _ taggers)(left _ _ last)(right _ _ last)).
Qed.

(** The old checker bill itself suffices for both receiving widths. *)
Theorem checked_widths G q V h z (paid:le G(Cost.bill q V h)z):
 derives G(And(Le(Q q V h)z)(Le(Ht q V h)z)).
Proof.
 pose(capacity:=ArithmeticScopeCarrier.carrier_bound _ _ _ paid).
 pose(depth:=transitive _ _ _ _ (Staged.store_floor G(Ht q V h))capacity).
 exact(and_intro _ _ _ (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(Q q V h))depth)depth).
Qed.

Lemma donor_widths G q V:derives G(And(Le q(Cost.donor q V))(Le V(Cost.donor q V))).
Proof.
 pose(base:=Workspace.price(Workspace.price q)).
 pose(widen:=ArithmeticTermTowerBounds.increasing 256 G(Add base V)).
 apply and_intro.
 - eapply transitive;[exact(ArithmeticTermTowerBounds.increasing 256 G q)|].
   eapply transitive;[exact(ArithmeticTermTowerBounds.increasing 256 G(Workspace.price q))|].
   exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G base V)widen).
 - exact(transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G base V)widen).
Qed.

Lemma entering G q V h:derives G(And(Le q(Q q V h))(Le V(Q q V h))).
Proof.
 pose(W:=Cost.donor q V). pose(start:=donor_widths G q V).
 assert(donor:le G W(Q q V h)).
 { eapply transitive;[exact(ArithmeticTermTowerBounds.increasing 1024 G W)|].
   eapply transitive;[exact(ArithmeticTermTowerBounds.increasing 1024 G(Board.b W))|apply ArithmeticAdditionCancellation.extend_right]. }
 exact(and_intro _ _ _ (transitive _ _ _ _ (and_left _ _ _ start)donor)
                       (transitive _ _ _ _ (and_right _ _ _ start)donor)).
Qed.

Local Lemma stop_room G e (entry:derives G(TraceEntry.entry e)):le G(Formation.stop e)(e 11).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 exact(PriorOccurrence.inside _ (TraceEntry.initial e) Zero (and_left _ _ _ entry)(zero _ _)).
Qed.

Lemma digit_room G e pos z (entry:derives G(TraceEntry.entry e))
 (before:le G pos(Formation.stop e))(mark:derives G(digit(e 14)(e 13)pos z)):
 le G z(e 0).
Proof.
 pose(frame:=and_left _ _ _ entry).
 pose(segment:=and_left _ _ _(and_right _ _ _(and_right _ _ _ frame))).
 pose(stop:=and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
 exact(ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ segment before (stop_room G e entry) mark stop).
Qed.

Record limits G (e:env) q V h := Limits {
 old_raw:le G q(e 0); old_depth:le G V(e 18);
 new_raw:le G(Q q V h)(e 0); new_depth:le G(Ht q V h)(e 18)
}.
#[global] Arguments old_raw {_ _ _ _ _} _.
#[global] Arguments old_depth {_ _ _ _ _} _.
#[global] Arguments new_raw {_ _ _ _ _} _.
#[global] Arguments new_depth {_ _ _ _ _} _.

Theorem from_cost G e q V h z (entry:derives G(TraceEntry.entry e))
 (paid:le G(Cost.bill q V h)z)(within:le G z(e 0)):limits G e q V h.
Proof.
 pose(widths:=checked_widths _ _ _ _ _ paid). pose(start:=entering G q V h).
 pose(raw:=transitive _ _ _ _ (and_left _ _ _ widths)within).
 assert(ambient:le G(Workspace.price(e 0))(e 18)).
 { let rec final p:=first[exact p|let tail:=constr:(and_right _ _ _ p)in final tail]in final entry. }
 pose(depth:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ raw)ambient).
 constructor;[exact(transitive _ _ _ _ (and_left _ _ _ start)raw)| |exact raw|exact depth].
 exact(transitive _ _ _ _ (and_right _ _ _ start)(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(Q q V h))depth)).
Qed.

Theorem at_digit G e pos z q V h (entry:derives G(TraceEntry.entry e))
 (before:le G pos(Formation.stop e))(mark:derives G(digit(e 14)(e 13)pos z))
 (paid:le G(Cost.bill q V h)z):limits G e q V h.
Proof. exact(from_cost _ _ _ _ _ _ entry paid(digit_room _ _ _ _ entry before mark)). Qed.

Theorem at_length G e len z q V h (entry:derives G(TraceEntry.entry e))
 (size:le G len(e 10))(mark:derives G(digit(e 14)(e 13)(SourceLengths.index 814(e 15)len)z))
 (paid:le G(Price.bill q V h)z):
 parts G q V h z * limits G e q V h * le G(Offset.bill q)(e 0).
Proof.
 pose(all:=split _ _ _ _ _ paid).
 pose(within:=digit_room G e _ z entry(SourceLengths.index_mono 814 G(e 15)len(e 10)size)mark).
 exact((all,from_cost _ _ _ _ _ _ entry(lookup all)within),transitive _ _ _ _ (shift all)within).
Qed.

(** Both digit values are the ones read from the trace. The four physical
    splits pay the full bill; the later digit still lies in source formation. *)
Theorem from_digits G e lo hi q z R H a (entry:derives G(TraceEntry.entry e))
 (source:Input.source G q R(Schedule.depth q)H a)
 (gap:le G(ArithmeticTowerFixedIteration.advance 4 lo)hi)(size:le G hi(e 10))
 (lower:derives G(digit(e 14)(e 13)(SourceLengths.index 814(e 15)lo)q))
 (upper:derives G(digit(e 14)(e 13)(SourceLengths.index 814(e 15)hi)z)):
 parts G q(Schedule.depth q)(Site.height a)z * limits G e q(Schedule.depth q)(Site.height a) *
 le G(Offset.bill q)(e 0).
Proof.
 pose(frame:=and_left _ _ _ entry).
 pose(sg:=and_left _ _ _(and_right _ _ _(and_right _ _ _ frame))).
 pose(fits:=transitive _ _ _ _ (SourceLengths.index_mono 814 G(e 15)hi(e 10)size)(stop_room G e entry)).
 pose(ticket:=Price.digits _ _ _ _ _ _ _ _ _ _ sg gap fits lower upper).
 exact(at_length _ _ _ _ _ _ _ entry size upper(Price.at_source _ _ _ _ _ _ source ticket)).
Qed.

Definition source_local G e q V h R H cap0 (bounds:limits G e q V h)
 (raw:derives G(model q R(Succ q)))(dim:derives G(Depth.model V H))(paid:le G cap0(e 8)):
 Independent.local G e q R V H cap0:=
 Independent.LocalBank _ _ _ _ _ _ _ raw dim(old_raw bounds)(old_depth bounds)paid.
Definition target_local G e q V h S D cap0 (bounds:limits G e q V h)
 (raw:derives G(model(Q q V h)S(Succ(Q q V h))))(dim:derives G(Depth.model(Ht q V h)D))(paid:le G cap0(e 8)):
 Independent.local G e(Q q V h)S(Ht q V h)D cap0:=
 Independent.LocalBank _ _ _ _ _ _ _ raw dim(new_raw bounds)(new_depth bounds)paid.
Print Assumptions split.
Print Assumptions at_digit.
Print Assumptions at_length.
Print Assumptions from_digits.
Print Assumptions source_local.
Print Assumptions target_local.
