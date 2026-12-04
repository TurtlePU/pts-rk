(** Spend the funded application board on the measured operator family. *)
From Stdlib Require Import List.
From ManuscriptFullCutApplication Require Replay.
From ManuscriptFullCutRoot Require Formation.
From ManuscriptFullCutObserver Require Tables.
From ManuscriptFullCutFunding Require Price Hardware Stage Publication.
From ManuscriptFullCutWalk Require Walk.
From ManuscriptShiftSchema Require Models.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptFundedBoard Require Board.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation key:=ManuscriptFullCutFunding.Price.key.
Local Abbreviation ext:=(binary GExtend).

Theorem at_stage G t tags W R a w p q h z S H O K L P F u lu b lb arg body i out j
 (cap:=key a p q)(e:=Stage.window W R a w p q S H O K L P F)
 (observe:Formation.worker ManuscriptFullCutObserver.Tables.X)
 (world:Agreement.trace G t tags)(room:derives G(Hardware.room t W cap z))
 (site:Stage.site G e(w 7)h(a 8)(w 1)(w 5))
 (operand:derives G(Publication.operand e u lu))(family:derives G(Publication.family e p(w 7)h b lb))
 (arg_choice:Agreement.occurrence G t tags(a 0)(a 1)(a 7)arg)
 (body_choice:FormationChoice.selected G t tags(w 0)(ext(a 1)(a 4))(a 5)body i)
 (result_choice:FormationChoice.selected G t tags(a 0)(a 1)(a 8)out j):
 derives G(Replay.agreement(t 0)(t 1)arg body out i j).
Proof.
 destruct site as [setup ambient tabs donor donor_height fam ht sub paid numbers].
 pose proof tabs as models;rewrite ManuscriptFullCutObserver.Tables.applied in models.
 pose(weak:=ManuscriptFullCutObserver.Tables.weak _ _ models).
 pose(raw:=and_left _ _ _(and_right _ _ _ setup)).
 pose(r:=and_right _ _ _ room).
 Local Ltac field h:=first[exact(and_left _ _ _ h)|let k:=constr:(and_right _ _ _ h)in field k].
 eapply(ManuscriptFullCutApplication.Replay.at_application G t tags _ W R(Board.V W cap)H(Board.Q W cap)S(Board.b W)(Board.U W)O
  (Stage.extras K L(Hardware.width W cap)F P)a p q(w 7)h(w 0)(w 3)(w 1)(w 5)u lu b lb arg body i out j
  observe tabs world raw(and_left _ _ _ setup)ambient(Models.fresh _ _ weak)(ManuscriptFullCutObserver.Tables.raw _ _ models)).
 all:first[field r|exact numbers|exact sub|exact operand|exact family|exact arg_choice|exact body_choice|exact result_choice].
Qed.
Print Assumptions at_stage.
