(** The family and result may be chosen at independent original occurrences.
    Both schedule digits and the donor are obtained from the application. *)
From SourceInduction Require SourceLengths.
From Stdlib Require Import List Lia.
From ManuscriptFinalApplication Require Donor.
From ManuscriptFullCutFunding Require Child Price Hardware.
From ManuscriptFullCutApplication Require Offered Replay Choices.
From ManuscriptFormationGraph Require RuleGraph CutClause.
From ManuscriptFormationOperator Require Application.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptShiftChoice Require Grade.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTypedSourceTreeViews
 ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticTypedSourceApplicationRules.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation key:=ManuscriptFullCutFunding.Price.key.

Theorem from_occurrence G t tags a p q arg ds body i out j
 (world:Agreement.trace G t tags)
 (app:derives G(row(t 20)(t 21)Tree[key a p q;RuleGraph.label RuleGraph.application a]))
 (occ:derives G(PhysicalOccurrence.occurs(t 20)(t 8)(key a p q)))
 (fn:derives G(row(t 20)(t 21)Tree[p;tj(a 0)(a 1)(a 6)(binary TPi(a 4)(a 5))]))
 (dn:derives G(row(t 0)(t 1)Natural[a 0;a 2]))(next:derives G(row(t 0)(t 1)Natural[ds;Succ(a 2)]))
 (operand:Agreement.occurrence G t tags(a 0)(a 1)(a 7)arg)
 (family:FormationChoice.selected G t tags ds(binary GExtend(a 1)(a 4))(a 5)body i)
 (result:FormationChoice.selected G t tags(a 0)(a 1)(a 8)out j):
 derives G(Replay.agreement(t 0)(t 1)arg body out i j).
Proof.
 pose(entry:=Agreement.entry _ _ _ world).
 eapply(Child.from_occurrence _ _ _ _ _ _ entry app occ).
 intros J f m bp hi bl lo W z data.
 pose(world':=Grade.trace_move _ _ _ _ _ m world).
 pose(ent:=Agreement.entry _ _ _ world').
 pose proof(m _ app)as tree;rewrite fact_rename in tree;cbn [map]in tree;
  unfold key in tree;rewrite Application.code_ren,CutClause.label_ren in tree.
 pose proof(m _ occ)as hit;rewrite PhysicalOccurrence.occurs_ren in hit;unfold key in hit;rewrite Application.code_ren in hit.
 pose proof(m _ fn)as op;rewrite fact_rename in op;cbn[map]in op;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename in op.
 pose proof(m _ dn)as num;pose proof(m _ next)as nxt;rewrite fact_rename in num,nxt.
 pose(fam:=Grade.selection_move _ _ _ _ _ _ _ _ _ _ m family);rewrite ArithmeticBinaryConstructors.binary_rename in fam.
 pose(after_list:=and_right _ _ _(and_right _ _ _ data)).
 pose(gap:=and_left _ _ _ after_list). pose(limit:=and_left _ _ _(and_right _ _ _ after_list)).
 pose(digits:=and_right _ _ _(and_right _ _ _ after_list)).
 pose(low:=and_left _ _ _ digits). pose(high:=and_right _ _ _ digits).
 pose(physical:=Hardware.at_application J(act f t)(act f a)(rn f p)(rn f q)lo hi W z ent tree hit gap limit low high).
 pose proof(and_left _ _ _(and_right _ _ _ data))as lb.
 unfold SourceLengths.binary_row in lb;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in lb.
 pose(before:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticCallBounds.forget_successor _ _ _ gap)))limit).
 pose(saved:=Donor.from_list J(act f t)W(rn f p)(rn f q) _ _ _ _ bl lo ent(and_left _ _ _ physical)op lb before low).
 unfold Replay.agreement;cbn[rename_formula];rewrite fact_rename.
 exact(Offered.from_operator J(act f t)(rn f tags)(act f a)(rn f p)(rn f q)lo hi W z(rn f arg)(rn f body)
  (rn f i)(rn f out)(rn f j)(rn f ds)(rn f(a 2)) world'(and_left _ _ _(and_left _ _ _ ent))
  tree hit gap limit low high num nxt(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m operand)
  fam(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m result)saved).
Qed.
Print Assumptions from_occurrence.
