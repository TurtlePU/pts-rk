(** A binder stage pays the measured weakening from a cap on its actual
    parent. The declaration key is used only for the physical source frame. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAdditionOrder.
From ManuscriptShiftFunding Require Price.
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
Record at_frame G (t:env) tags q R H a c out cap:Type:=Frame {
 trace:Agreement.trace G t tags;
 raw:derives G(model q R(Succ q));
 dim:derives G(Depth.model(Schedule.depth q)H);
 physical:Physical.frame G q R(Schedule.depth q)H a c;
 ticket:le G(it Price.levels q)out;
 inside:le G out(t 0);
 height:le G cap(t 8)
}.
Set Implicit Arguments.
Arguments trace {_ _ _ _ _ _ _ _ _ _} _.
Arguments raw {_ _ _ _ _ _ _ _ _ _} _.
Arguments dim {_ _ _ _ _ _ _ _ _ _} _.
Arguments physical {_ _ _ _ _ _ _ _ _ _} _.
Arguments ticket {_ _ _ _ _ _ _ _ _ _} _.
Arguments inside {_ _ _ _ _ _ _ _ _ _} _.
Arguments height {_ _ _ _ _ _ _ _ _ _} _.
Unset Implicit Arguments.
Definition move G J f t tags q R H a c out cap (m:mv G J f)(s:at_frame G t tags q R H a c out cap):
 at_frame J(act f t)(rn f tags)(rn f q)(rn f R)(rn f H)(act f a)(rn f c)(rn f out)(rn f cap).
Proof.
 constructor.
 - exact(Grade.trace_move _ _ _ _ _ m (trace s)).
 - pose proof(m _ (raw s))as r;rewrite model_rename in r;exact r.
 - pose proof(m _ (dim s))as r;rewrite Depth.model_ren in r;unfold Schedule.depth,Workspace.price in r;rewrite ArithmeticTermTowerBounds.iterate_rename in r;exact r.
 - exact(Step.move_frame _ _ _ _ _ _ _ _ m (physical s)).
 - pose proof(m _ (ticket s))as r;cbn [rename_formula]in r;rewrite ArithmeticTermTowerBounds.iterate_rename in r;exact r.
 - exact(m _ (inside s)).
 - exact(m _ (height s)).
Defined.

Theorem child G c h cap (within:le G h c)(room:le G(Add(Succ c)c)cap):
 le G(Add(Succ c)h)cap.
Proof. exact(transitive _ _ _ _ (ArithmeticAdditionOrder.right_monotone G h c(Succ c)within)room). Qed.
Print Assumptions child.
