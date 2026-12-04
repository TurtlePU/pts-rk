(** Assemble both real boards and read back the synchronized original typing
    proof at the independent selected formation. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticTermTowerBounds.
From ManuscriptShiftOlder Require Evidence Joined.
From ManuscriptShiftPrepare Require Donor.
From ManuscriptShiftAllocator Require Endpoint Point.
From ManuscriptFundedBoard Require Board.
From ManuscriptStandaloneWeak Require Site Prepare.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation P:=Workspace.price.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q B a:=(Board.Q(P B)(Site.height a)).
Local Abbreviation Vb B a:=(Board.V(P B)(Site.height a)).
Theorem prepared G t tags q R V H a u cap K x l left i right j B source
 (ev:Evidence.input G t tags q R V H a u cap K x l left i right j)
 (target:a 14=U u)(old:le G q(P B))(rw:le G(Q B a)(t 0))(dw:le G(Vb B a)(t 18))(clock:le G(Site.height a)cap)
 (D:Site.rows G(P B)source V H a)(raw:derives G(model(P B)source(Succ(P B))))(dim:derives G(Depth.model V H))
 (old_height:le G V(P B))(fit:forall k,k<17->le G(a k)B):derives G(Evidence.result(t 0)(t 1)left i right j).
Proof.
 eapply(Endpoint.from_rows G B source V H a _ D raw dim old_height fit).
 intros J f m S D0 O T A N W b Q0 e _ _ _ pt.
 rewrite Evidence.moved. pose(v:=Evidence.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m ev).
 pose proof(m _ old)as inc;cbn [rename_formula]in inc;rewrite Donor.price_ren in inc.
 pose proof(m _ rw)as raw_room;pose proof(m _ dw)as ht_room;cbn [rename_formula]in raw_room,ht_room.
 rewrite Board.q_ren,Donor.price_ren in raw_room;rewrite Board.v_ren,Donor.price_ren in ht_room.
 assert(tg:b 14=U(rn f u))by(unfold b,act;rewrite target,ArithmeticArgumentPruning.unary_rename;reflexivity).
 exact(Joined.from_point J(act f t) _ _ _ _ _ b _ _ _ _ _ _ _ _ _ e v pt tg inc raw_room ht_room(m _ clock)).
Qed.
Theorem at_donor G t tags q R V H a u cap K x l left i right j B
 (ev:Evidence.input G t tags q R V H a u cap K x l left i right j)
 (source:a 10=U u)(target:a 14=U u)(old:le G q(P B))
 (rw:le G(Q B a)(t 0))(dw:le G(Vb B a)(t 18))(clock:le G(Site.height a)cap):
 Donor.use G B V H a(Evidence.result(t 0)(t 1)left i right j).
Proof.
 intros J f mv0 S A dd b raw dim debt fit rows.
 pose proof(mv0 _ old)as inc;cbn [rename_formula]in inc;rewrite Donor.price_ren in inc.
 pose proof(mv0 _ rw)as raw_room;pose proof(mv0 _ dw)as ht_room;cbn [rename_formula]in raw_room,ht_room.
 rewrite Board.q_ren,Donor.price_ren in raw_room;rewrite Board.v_ren,Donor.price_ren in ht_room.
 pose(v:=Evidence.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 ev).
 rewrite Evidence.moved.
 assert(tg:b 14=U(rn f u))by(change(rn f(a 14)=U(rn f u));rewrite target,ArithmeticArgumentPruning.unary_rename;reflexivity).
 exact(prepared J(act f t)(rn f tags)(rn f q)(rn f R)(rn f V)(rn f H)b(rn f u)(rn f cap)(rn f K)(rn f x)(rn f l)
 (rn f left)(rn f i)(rn f right)(rn f j)(rn f B)S v tg inc raw_room ht_room(mv0 _ clock)rows raw dim debt fit).
Qed.
Print Assumptions prepared.
Print Assumptions at_donor.
