(** Use the same raw, tagger and depth receivers with the supplied parent
    cap for both measured formations. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds.
From ManuscriptFaithfulNewest Require Prepare.
From ManuscriptFaithfulFlexible Require Stage.
From ManuscriptShiftOlder Require Evidence Install.
From ManuscriptShiftPrepare Require Entrance.
From ManuscriptShiftFunding Require Price Rooms.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptLookupFull Require Rows.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptStandaloneWeak Require Input Site Lookup.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row q R op xs:=(fact R(Succ q)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).

Theorem at_ready G t tags q R H a c out cap p h X Y u K x l left i right j
 (s:Stage.at_frame G t tags q R H a c out cap)
 (tree:derives G(row q R Tree[p;tj(a 0)(a 1)X(U u)]))
 (depth:derives G(Depth.tree(Schedule.depth q)H p h))(clock:le G(Add(Succ c)h)cap)
 (tagger:derives G(Rows.tags q K))(ready:derives G(TagPackets.ready_formula q K p x l))
 (shifted:derives G(row q R Shift[Zero;X;Y]))
 (before:FormationChoice.selected G t tags(a 0)(a 1)X left i)
 (after:FormationChoice.selected G t tags(a 3)(ext(a 1)(a 4))Y right j):
 derives G(Evidence.result(t 0)(t 1)left i right j).
Proof.
 pose(b:=Physical.layout a c X(U u)p h).
 pose(v:=Lookup.at_sort b X u).
 pose(F:=Stage.physical s).
 pose(D:=Input.Source G q R(Schedule.depth q)H v (Physical.extension F)(Physical.tree F)(Physical.height F)tree depth).
 pose(parts:=Rooms.split _ _ _ _ _ (Price.at_source _ _ _ _ _ _ D(Stage.ticket s))).
 pose(limits:=Rooms.from_cost _ _ _ _ _ _ (Agreement.entry _ _ _ (Stage.trace s))(Rooms.lookup parts)(Stage.inside s)).
 pose(local:=Rooms.source_local _ _ _ _ _ _ _ _ limits(Stage.raw s)(Stage.dim s)(Stage.height s)).
 pose(hfit:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G(Succ c)h)clock).
 pose(recorded:=and_intro _ _ _ (and_intro _ _ _ tree(and_intro _ _ _ depth hfit))(and_intro _ _ _ tagger ready)).
 eapply(ManuscriptFaithfulNewest.Prepare.at_shift G q R(Schedule.depth q)H b X Y u _ D(Stage.raw s)(Stage.dim s)shifted).
 apply(ManuscriptShiftOlder.Install.at_donor G t tags q R(Schedule.depth q)H(Entrance.layout v Y)u cap K x l left i right j _).
 - constructor;[exact(Stage.trace s)|exact local|exact recorded|exact(Input.number D)|exact(Input.successor D)|
   exact before|exact after|exact(transitive _ _ _ _ (Rooms.shift parts)(Stage.inside s))].
 - reflexivity.
 - reflexivity.
 - exact(and_left _ _ _(Rooms.donor_widths G q(Schedule.depth q))).
 - exact(Rooms.new_raw limits).
 - exact(Rooms.new_depth limits).
 - exact clock.
Qed.
Print Assumptions at_ready.
