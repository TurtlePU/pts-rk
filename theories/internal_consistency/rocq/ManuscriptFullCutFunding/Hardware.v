(** The physical application selects the cap. The lower source digit is
    the raw width, and three splits pay every auxiliary certificate. *)
From Stdlib Require Import List.
From ManuscriptFullCutFunding Require Price Tables.
From ManuscriptFormationOperator Require Staged Application.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptHeightEquality Require TraceEntry Formation.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptShiftFunding Require Rooms.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagPackets Storage.
From ManuscriptShiftNodes Require Space.
From ManuscriptCutOffset Require Allocate.
From ManuscriptFundedBoard Require Board.
From ManuscriptArithmeticPass Require Workspace.
From SourceInduction Require SourceLengths.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticTermTowerBounds ArithmeticBoundedDigits ArithmeticCallBounds
 ArithmeticAdditionCancellation ArithmeticFiniteSetActions ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation pos t i:=(SourceLengths.index 814(t 15)i).
Local Abbreviation digit t i v:=(ArithmeticBoundedDigits.digitF(t 14)(t 13)(pos t i)v).
Definition width W c:=Space.width W(Board.Q W c).
Definition bank G W c:=Tables.bank G(Board.Q W c)(Board.V W c)(Board.U W)
 (Storage.ceiling W)(Storage.ceiling(Board.Q W c))(width W c).
Definition room (t:env) W c z:=And(Le(t 20)W)(And(Le W(t 0))(And(Le(Board.Q W c)(t 0))
 (And(Le(Board.V W c)(t 18))(And(Le(width W c)(t 0))(And(Le c(t 8))(Le(ManuscriptFullCutFunding.Price.bill W c)z)))))).
Lemma width_ren W c f:rn f(width W c)=width(rn f W)(rn f c).
Proof. unfold width,Space.width,Workspace.price,Space.fields;rewrite ArithmeticTermTowerBounds.iterate_rename;
 cbn [rename_term];rewrite !TagPackets.ceiling_ren,Board.q_ren;reflexivity. Qed.
Lemma bill_ren W c f:rn f(ManuscriptFullCutFunding.Price.bill W c)=ManuscriptFullCutFunding.Price.bill(rn f W)(rn f c).
Proof. unfold ManuscriptFullCutFunding.Price.bill;fold(width W c);unfold ArithmeticFiniteSetActions.capacity;cbn [rename_term];
 rewrite !TagPackets.ceiling_ren,Board.q_ren,Board.v_ren,width_ren;reflexivity. Qed.
Lemma room_ren t W c z f:rename_formula f(room t W c z)=room(act f t)(rn f W)(rn f c)(rn f z).
Proof. unfold room;cbn [rename_formula];rewrite Board.q_ren,Board.v_ren,width_ren,bill_ren;reflexivity. Qed.

Theorem at_application G t a p q lo hi W z (entry:derives G(TraceEntry.entry t))
 (app:derives G(fact(t 21)(Succ(t 20))Tree[ManuscriptFullCutFunding.Price.key a p q;RuleGraph.label RuleGraph.application a]))
 (occ:derives G(PhysicalOccurrence.occurs(t 20)(t 8)(ManuscriptFullCutFunding.Price.key a p q)))
 (gap:le G(Succ(Succ(Succ lo)))hi)(size:le G hi(t 10))
 (lower:derives G(digit t lo W))(upper:derives G(digit t hi z)):
 derives G(room t W(ManuscriptFullCutFunding.Price.key a p q)z).
Proof.
 pose(root:=and_left _ _ _(and_right _ _ _(and_left _ _ _ entry))).
 pose(parts:=and_right _ _ _(and_right _ _ _(and_left _ _ _ entry))).
 pose(tower:=and_left _ _ _ parts). pose(start:=and_right _ _ _ parts).
 assert(stop:le G(Formation.stop t)(t 11)).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   exact(PriorOccurrence.inside _ (TraceEntry.initial t) Zero(and_left _ _ _ entry)(zero _ _)). }
 pose(last:=SourceLengths.index_mono 814 G(t 15)hi(t 10)size).
 pose(fits:=transitive _ _ _ _ last stop).
 pose(leaves:=ArithmeticCallBounds.forget_successor _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticCallBounds.forget_successor _ _ _ gap))).
 pose(low:=transitive _ _ _ _ (SourceLengths.index_mono 814 G(t 15)lo hi leaves)fits).
 assert(first:le G(t 15)(pos t lo))by apply ArithmeticAdditionCancellation.extend_right.
 pose(startW:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ tower first low(and_left _ _ _ start)lower).
 pose(source:=transitive _ _ _ _ (and_left _ _ _(and_right _ _ _ start))startW).
 pose(key_fit:=Payment.within _ _ _ _ _ 0 app).
 pose(paid:=ManuscriptFullCutFunding.Price.from_digits _ _ _ _ _ _ _ _ _ _ _ _ tower gap fits lower upper(reflexive _ _)(transitive _ _ _ _ key_fit source)).
 pose(upper_room:=Rooms.digit_room _ _ _ _ entry last upper).
 pose(total:=transitive _ _ _ _ paid upper_room).
 pose(c:=ManuscriptFullCutFunding.Price.key a p q).
 assert(six:le G(Board.V W c)(t 0)).
 { eapply transitive;[apply Staged.store_floor|];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact total]. }
 pose(target:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(Board.Q W c))six).
 assert(old:le G W(Board.Q W c)).
 { eapply transitive;[exact(ArithmeticTermTowerBounds.increasing 1024 G W)|].
   eapply transitive;[exact(ArithmeticTermTowerBounds.increasing 1024 G(Board.b W))|apply ArithmeticAdditionCancellation.extend_right]. }
 assert(depth:le G(Workspace.price(t 0))(t 18)).
 { let rec tail h:=first[exact h|let r:=constr:(and_right _ _ _ h)in tail r]in tail entry. }
 assert(full:le G(width W c)(t 0)).
 { eapply transitive;[apply Staged.store_floor|];eapply transitive;[|exact total].
   do 2(eapply transitive;[apply ArithmeticDigitBounds.extend_left|]);apply ArithmeticDigitBounds.extend_left. }
 pose(within:=PhysicalOccurrence.below_root _ _ _ _(Payment.within _ _ _ _ _ 0(and_right _ _ _ root))key_fit occ).
 repeat first[exact source|exact(transitive _ _ _ _ old target)|exact target|
  exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ target)depth)|exact full|exact within|exact paid|apply and_intro].
Qed.

Theorem from_digits G t a p q lo hi W z Z (entry:derives G(TraceEntry.entry t))
 (app:derives G(fact(t 21)(Succ(t 20))Tree[ManuscriptFullCutFunding.Price.key a p q;RuleGraph.label RuleGraph.application a]))
 (occ:derives G(PhysicalOccurrence.occurs(t 20)(t 8)(ManuscriptFullCutFunding.Price.key a p q)))
 (gap:le G(Succ(Succ(Succ lo)))hi)(size:le G hi(t 10))
 (lower:derives G(digit t lo W))(upper:derives G(digit t hi z))
 (use:forall J f,mv G J f->forall S H O K L P F,let c:=ManuscriptFullCutFunding.Price.key(act f a)(rn f p)(rn f q)in
   bank J(rn f W)c S H O K L P F->derives J(room(act f t)(rn f W)c(rn f z))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose(c:=ManuscriptFullCutFunding.Price.key a p q). pose(funds:=at_application _ _ _ _ _ _ _ _ _ entry app occ gap size lower upper).
 eapply(Tables.open_tables G(Board.Q W c)(Board.V W c)(Board.U W)(Storage.ceiling W)(Storage.ceiling(Board.Q W c))(width W c)Z).
 intros J f m S H O K L P F tables. unfold Board.U in tables;rewrite !TagPackets.ceiling_ren,Board.q_ren,Board.v_ren,Allocate.images_ren,width_ren in tables.
 unfold c,ManuscriptFullCutFunding.Price.key in tables;rewrite Application.code_ren in tables.
 apply(use J f m S H O K L P F tables);pose proof(m _ funds)as paid;rewrite room_ren in paid;
 unfold ManuscriptFullCutFunding.Price.key in paid;rewrite Application.code_ren in paid;exact paid.
Qed.
Print Assumptions from_digits.
