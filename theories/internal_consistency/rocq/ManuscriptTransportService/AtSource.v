(** Compare the independent body occurrences in the trace that paid for the
    two replay boards. The intake selects all original proof keys itself. *)
From Stdlib Require Import List.
From ManuscriptAdjacentTransport Require Context.
From ManuscriptMeasuredRebase Require Public Insertion Converted Endpoint.
From ManuscriptMeasuredRoot Require Start Root.
From ManuscriptChangedBinders Require Change Funding Typed.
From ManuscriptTransportIntake Require Source.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptFormationOperator Require Side Staged.
From ManuscriptShiftChoice Require Grade.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation rn := rename_term.
Local Abbreviation ext := (binary GExtend).

Definition agreement := forall G trace tags B R V H a d c h x T y u cap lhs rhs,
 Public.inputs G B R V H a d c h x T y u ->
 Context.comparison G trace tags B cap a x lhs rhs ->
 le G (Insertion.ceiling a h) cap -> le G (Converted.height a d) cap ->
 le G (Endpoint.fee a d h) cap -> derives G (Eq lhs rhs).

Lemma width G lo cap (fund : le G cap lo) :
 le G (Start.raw_width (Public.Q (Funding.source lo) cap) cap) (Funding.middle lo).
Proof.
  pose (banks := Funding.boards G lo cap fund).
  pose (fee := ArithmeticScopeCarrier.carrier_bound _ _ _ banks).
  eapply transitive; [|exact fee].
  eapply transitive; [|apply Staged.store_floor].
  apply (ArithmeticTermTowerBounds.increasing 256).
Qed.

Theorem from_saved (agree : agreement) G trace tags lo S v p q cap x T lhs rhs
 (world : Agreement.trace G trace tags)
 (l : Agreement.occurrence G trace tags (v 3) (ext (v 1) (v 4)) x lhs)
 (r : Agreement.occurrence G trace tags (v 3) (ext (v 1) (v 5)) x rhs)
 (room : le G (Funding.middle lo) (trace 0)) (clock : le G cap (trace 8))
 (D : Change.input G lo S v p q cap x T)
 (dl : derives G (Side.saved lo (Typed.declaration v false) p))
 (dr : derives G (Side.saved lo (Typed.declaration v true) p))
 (body : derives G (Side.saved lo (Typed.inner v false x T) q)) : derives G (Eq lhs rhs).
Proof.
  pose (paid := transitive _ _ _ _ (width G lo cap (Change.clock _ _ _ _ _ _ _ _ _ D)) room).
  eapply (Source.from_saved _ _ _ _ _ _ _ _ _ _ D dl dr body).
  intros J f m R H c hc cd hd k h A1 C1 y u dd a witnesses original child ins var cut.
  pose proof (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m l) as left.
  pose proof (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m r) as right.
  rewrite ArithmeticBinaryConstructors.binary_rename in left,right.
  pose proof (m _ paid) as w; cbn [rename_formula] in w;
    rewrite Root.q_ren,Public.q_ren,Funding.source_ren in w.
  pose (cmp := Context.Compare J (act f trace) (rn f tags) (Funding.source (rn f lo))
    (rn f cap) a (rn f x) (rn f lhs) (rn f rhs)
    (Grade.trace_move _ _ _ _ _ m world) left right w (m _ clock)).
  exact (agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ original cmp ins var cut).
Qed.
Print Assumptions from_saved.
