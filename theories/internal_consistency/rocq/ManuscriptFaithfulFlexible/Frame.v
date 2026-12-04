(** The caller provides the replay height from the actual binder site.
    Both independently chosen full annotations are observed on the trace. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticTermTowerBounds ArithmeticModelCarrier.
From ManuscriptFaithfulFlexible Require Stage Install.
From ManuscriptShiftOlder Require Evidence.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptShiftChoice Require Grade.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptLookupFull Require Mark Rows.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row q R op xs:=(fact R(Succ q)op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).

Theorem at_shift G t tags q R H a c out cap p h X Y u left i right j
 (s:Stage.at_frame G t tags q R H a c out cap)
 (tree:derives G(row q R Tree[p;tj(a 0)(a 1)X(U u)]))
 (depth:derives G(Depth.tree(Schedule.depth q)H p h))(clock:le G(Add(Succ c)h)cap)
 (shifted:derives G(row q R Shift[Zero;X;Y]))
 (before:FormationChoice.selected G t tags(a 0)(a 1)X left i)
 (after:FormationChoice.selected G t tags(a 3)(ext(a 1)(a 4))Y right j):
 derives G(Evidence.result(t 0)(t 1)left i right j).
Proof.
 eapply(Mark.choose G q R(Schedule.depth q)p(a 0)(a 1)X(U u) _ (Stage.raw s)(reflexive _ _)tree).
 intros J f m K x l _ _ _ tagger ready. rewrite Evidence.moved.
 pose proof(m _ tree)as tr;rewrite fact_rename in tr;cbn [map]in tr;
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in tr.
 pose proof(m _ depth)as ht;unfold Depth.tree in ht;rewrite DepthView.row_ren in ht;
 unfold Schedule.depth,Workspace.price in ht;rewrite ArithmeticTermTowerBounds.iterate_rename in ht.
 pose proof(m _ shifted)as sh;rewrite fact_rename in sh.
 pose proof(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m after)as choice;
 rewrite ArithmeticBinaryConstructors.binary_rename in choice.
 exact(Install.at_ready J(act f t)(rn f tags)(rn f q)(rn f R)(rn f H)(act f a)(rn f c)(rn f out)(rn f cap)
  (rn f p)(rn f h)(rn f X)(rn f Y)(rn f u)K x l(rn f left)(rn f i)(rn f right)(rn f j)
  (Stage.move _ _ _ _ _ _ _ _ _ _ _ _ m s)tr ht(m _ clock)tagger ready sh
  (Grade.selection_move _ _ _ _ _ _ _ _ _ _ m before)choice).
Qed.

Theorem newest G t tags q R H a c out cap Y left i right j
 (s:Stage.at_frame G t tags q R H a c out cap)
 (room:le G(Add(Succ c)c)cap)
 (found:derives G(row q R Lookup[ext(a 1)(a 4);Zero;Y]))
 (before:FormationChoice.selected G t tags(a 0)(a 1)(a 4) left i)
 (after:FormationChoice.selected G t tags(a 3)(ext(a 1)(a 4))Y right j):
 derives G(Evidence.result(t 0)(t 1)left i right j).
Proof.
 pose(F:=Stage.physical s).
 exact(at_shift G t tags q R H a c out cap c c(a 4)Y(a 5)left i right j s(Physical.tree F)(Physical.height F)
  room(VariableContext.head_type _ _ _ _ _ _ (Stage.raw s)found)before after).
Qed.

Print Assumptions at_shift.
Print Assumptions newest.
