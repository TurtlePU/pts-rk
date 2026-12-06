(** The declaration frame, its comparison trace and its four-block budget
    are shared by the head and tail lookup cases. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBoundedDigits ArithmeticTowerFixedIteration.
From SourceInduction Require SourceLengths.
From ManuscriptShiftFunding Require Price Rooms.
From ManuscriptShiftChoice Require Grade.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Step.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Record at_frame G (t:env) tags q R H a c out:Type:=Frame {
 trace:Agreement.trace G t tags;
 raw:derives G(model q R(Succ q));
 dim:derives G(Depth.model(Schedule.depth q)H);
 physical:Physical.frame G q R(Schedule.depth q)H a c;
 ticket:le G(it Price.levels q)out;
 inside:le G out(t 0);
 height:le G(Step.parent a c)(t 8)
}.
Set Implicit Arguments.
Arguments trace {_ _ _ _ _ _ _ _ _} _.
Arguments raw {_ _ _ _ _ _ _ _ _} _.
Arguments dim {_ _ _ _ _ _ _ _ _} _.
Arguments physical {_ _ _ _ _ _ _ _ _} _.
Arguments ticket {_ _ _ _ _ _ _ _ _} _.
Arguments inside {_ _ _ _ _ _ _ _ _} _.
Arguments height {_ _ _ _ _ _ _ _ _} _.
Unset Implicit Arguments.
Definition move G J f t tags q R H a c out (m:mv G J f)(s:at_frame G t tags q R H a c out):
 at_frame J(act f t)(rn f tags)(rn f q)(rn f R)(rn f H)(act f a)(rn f c)(rn f out).
Proof.
 constructor.
 - exact(Grade.trace_move _ _ _ _ _ m (trace s)).
 - pose proof(m _ (raw s))as r;rewrite model_rename in r;exact r.
 - pose proof(m _ (dim s))as r;rewrite Depth.model_ren in r;unfold Schedule.depth,Workspace.price in r;rewrite ArithmeticTermTowerBounds.iterate_rename in r;exact r.
 - exact(Step.move_frame _ _ _ _ _ _ _ _ m (physical s)).
 - pose proof(m _ (ticket s))as r;cbn [rename_formula]in r;rewrite ArithmeticTermTowerBounds.iterate_rename in r;exact r.
 - exact(m _ (inside s)).
 - pose proof(m _ (height s))as r;cbn [rename_formula]in r;rewrite Step.parent_ren in r;exact r.
Defined.
Theorem from_digits G t tags q R H a c out lo hi
 (world:Agreement.trace G t tags)(src:derives G(model q R(Succ q)))(md:derives G(Depth.model(Schedule.depth q)H))
 (site:Physical.frame G q R(Schedule.depth q)H a c)
 (gap:le G(ArithmeticTowerFixedIteration.advance 4 lo)hi)(within:le G hi(t 10))
 (lower:derives G(ArithmeticBoundedDigits.digitF(t 14)(t 13)(SourceLengths.index 814(t 15)lo)q))
 (upper:derives G(ArithmeticBoundedDigits.digitF(t 14)(t 13)(SourceLengths.index 814(t 15)hi)out))
 (limit:le G(Step.parent a c)(t 8)):at_frame G t tags q R H a c out.
Proof.
 pose(entry:=Agreement.entry _ _ _ world).
 pose(sg:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _ entry)))).
 pose(position:=SourceLengths.index_mono 814 G(t 15)hi(t 10)within).
 pose(fits:=transitive _ _ _ _ position(Rooms.stop_room G t entry)).
 exact(Frame _ _ _ _ _ _ _ _ _ world src md site (Price.digits _ _ _ _ _ _ _ _ _ _ sg gap fits lower upper)
  (Rooms.digit_room _ _ _ _ entry position upper)limit).
Qed.
Print Assumptions from_digits.
