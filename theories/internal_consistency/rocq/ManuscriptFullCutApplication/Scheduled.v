(** The physical application buys the complete root observation in its next
    source digit. The operator premise contributes only its measured parts. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
From SourceInduction Require SourceLengths.
From ManuscriptFullCutApplication Require Consume Choices Replay.
From ManuscriptFullCutRoot Require Formation.
From ManuscriptFullCutObserver Require Tables.
From ManuscriptFullCutFunding Require Price Root.
From ManuscriptFullCutWalk Require Walk.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptShiftChoice Require Grade.
From ManuscriptFormationGraph Require RuleGraph ProductRows Application.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFundedBoard Require Board.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation key:=ManuscriptFullCutFunding.Price.key.
Definition digit (t:env)i v:=ArithmeticBoundedDigits.digitF(t 14)(t 13)(SourceLengths.index 814(t 15)i)v.

Theorem from_family G t tags a w p q h lo hi W R V H z arg body i out j
 (observe:Formation.worker ManuscriptFullCutObserver.Tables.X)
 (world:Agreement.trace G t tags)
 (app:derives G(row(t 20)(t 21)Tree[key a p q;RuleGraph.label RuleGraph.application a]))
 (occ:derives G(PhysicalOccurrence.occurs(t 20)(t 8)(key a p q)))
 (gap:le G(Succ(Succ(Succ lo)))hi)(size:le G hi(t 10))(lower:derives G(digit t lo W))(upper:derives G(digit t hi z))
 (raw:derives G(model W R(Succ W)))(earlier:derives G(Depth.model V H))(grow:le G V(Board.V W(key a p q)))
 (guard:derives G(RuleGraph.guard(t 20)(t 21)RuleGraph.application a))
 (operand:derives G(row(t 20)(t 21)Tree[q;tj(a 0)(a 1)(a 7)(a 4)]))
 (forms:derives G(ProductRows.data(ManuscriptFormationGraph.Application.env_for W R V H(a 0)(a 1)(a 4)(a 5)p)w))
 (depth:derives G(Depth.tree V H(w 7)h))(below:le G h p)
 (arg_choice:Agreement.occurrence G t tags(a 0)(a 1)(a 7)arg)
 (body_choice:FormationChoice.selected G t tags(w 0)(ext(a 1)(a 4))(a 5)body i)
 (result_choice:FormationChoice.selected G t tags(a 0)(a 1)(a 8)out j):
 derives G(Replay.agreement(t 0)(t 1)arg body out i j).
Proof.
 eapply(ManuscriptFullCutFunding.Root.from_digits G t a w p q h lo hi W R V H z _
   (Agreement.entry _ _ _ world)app occ gap size lower upper raw earlier grow guard operand forms depth below).
 intros J f m S HH O K L P F u lu b lb e room site old family.
 unfold Replay.agreement. cbn [rename_formula]. rewrite fact_rename.
 pose(oc:=Choices.occurrence_move _ _ _ _ _ _ _ _ _ m arg_choice).
 pose(fc:=Grade.selection_move _ _ _ _ _ _ _ _ _ _ m body_choice).
 rewrite ArithmeticBinaryConstructors.binary_rename in fc.
 exact(Consume.at_stage J(act f t)(rn f tags)(rn f W)(rn f R)(act f a)(act f w)(rn f p)(rn f q)(rn f h)(rn f z)
 S HH O K L P F u lu b lb(rn f arg)(rn f body)(rn f i)(rn f out)(rn f j)observe
 (Grade.trace_move _ _ _ _ _ m world)room site old family oc fc(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m result_choice)).
Qed.
Print Assumptions from_family.
