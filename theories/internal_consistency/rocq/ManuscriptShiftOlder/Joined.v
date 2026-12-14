(** Compare both independent choices at the literal proof returned by the
    synchronized replay. The receiver of the final Shift is the trace itself. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticBinaryConstructors.
From ManuscriptShiftOlder Require Evidence.
From ManuscriptShiftAllocator Require Point.
From ManuscriptShiftReadback Require Readback.
From ManuscriptShiftSchema Require Schema Models.
From ManuscriptShiftComparison Require Independent.
From ManuscriptLookupFull Require Carry.
From ManuscriptStandaloneWeak Require Site.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationGraph Require CutState.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptArithmeticDecoration Require TagInductionRules.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).
Theorem from_point G t tags q R V H a u cap K x l left i right j e
 (initial:Evidence.input G t tags q R V H a u cap K x l left i right j)
 (point:Point.result G e a)(target_sort:a 14=U u)
 (inc:le G q(e 1))(raw_room:le G(e 5)(t 0))(height_room:le G(e 3)(t 18))(clock:le G(Site.height a)cap):
 derives G(Evidence.result(t 0)(t 1)left i right j).
Proof.
 pose(M:=Point.observed _ _ _ point).
 assert(seen:derives G(Schema.tag e true(a 11)x l)).
 { destruct initial as [_ _ prior _ _ _ _ _]. pose(tag:=and_right _ _ _ prior).
   exact(and_left _ _ _(Carry.ready _ _ _ _ _ _ _ _ inc(and_left _ _ _ tag)(Models.original _ _ M)(and_right _ _ _ tag))). }
 pose(raw:=Point.raw _ _ _ point). pose(dim:=Point.depth _ _ _ point).
 pose(bigger:=transitive _ _ _ _ inc(Point.included _ _ _ point)).
 eapply(Readback.read G e(a 11)(a 0)(a 1)(a 9)(a 10)(a 3)(ext(a 1)(a 4))(a 13)(a 14)
  (Site.height a)Zero(Succ Zero)x l _ (Point.included _ _ _ point)raw(Models.fresh _ _ M)
  (Point.old _ _ _ point)seen(Point.image _ _ _ point)(Point.cutoff _ _ _ point)(Point.amount _ _ _ point)(Point.answer _ _ _ point)).
 intros J f mv0 p h y m stored paid marked offset.
 rewrite Evidence.moved. pose(D:=Evidence.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 initial).
 destruct D as [world old prior num double old_choice new_choice fee].
 pose proof(mv0 _ raw)as dst;rewrite model_rename in dst.
 pose proof(mv0 _ dim)as ht;rewrite Depth.model_ren in ht.
 pose proof(mv0 _ (Models.fresh _ _ M))as tagger;rewrite TagInductionRules.model_ren in tagger.
 pose proof(mv0 _ (Models.graph _ _ M))as aux;unfold ManuscriptShiftNodes.Edges.graph in aux;rewrite ArithmeticOffsetShiftProgram.model_rename in aux.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename,target_sort,ArithmeticArgumentPruning.unary_rename in stored.
 pose(new:=Independent.LocalBank J(act f t)(rn f(e 5))(rn f(e 6))(rn f(e 3))(rn f(e 4))(rn f cap)
  dst ht(mv0 _ raw_room)(mv0 _ height_room)(Independent.height_room old)).
 pose(measured:=and_right _ _ _ stored).
 pose(after:=and_intro _ _ _ (and_intro _ _ _ (and_left _ _ _ measured)(and_intro _ _ _ (and_right _ _ _ measured)(transitive _ _ _ _ paid(mv0 _ clock))))
   (and_intro _ _ _ tagger marked)).
 pose(dn:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mv0 _ bigger)(Independent.original old)dst double).
 pose(trace_raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
 eapply Independent.from_rows;[exact world|exact old|exact new|exact prior|exact after|exact num|exact dn|
  exact old_choice|exact new_choice|exact dst|exact aux|exact offset|exact trace_raw|exact fee].
Qed.
Print Assumptions from_point.
