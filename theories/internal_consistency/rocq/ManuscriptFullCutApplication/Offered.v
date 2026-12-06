(** The original regularity induction places the operator's measured
    formation in its child-list digit. Open it at that same digit. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigitSubstitution ArithmeticTermTowerBounds
 ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors.
From SourceInduction Require SourceLengths Assembler.
From ManuscriptFullCutApplication Require Physical Scheduled Choices Replay.
From ManuscriptFullCutFunding Require Price Root Prior.
From ManuscriptFormationOperator Require Application Reserve.
From ManuscriptFormationGraph Require RuleGraph CutClause.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptTraceRegularity Require Trace Children.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptShiftChoice Require Grade.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rn := rename_term.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation key := ManuscriptFullCutFunding.Price.key.

Lemma digit_ren t i W f : rename_formula f (Scheduled.digit t i W) =
 Scheduled.digit (act f t) (rn f i) (rn f W).
Proof. unfold Scheduled.digit. rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename, SourceLengths.index_ren. reflexivity. Qed.

Section Application.
Context (G:list formula) (t:env) (tags:term) (a:env) (p q lo hi W z arg B i out j dd n:term).
Context (world:Agreement.trace G t tags)
 (old:derives G(model(t 20)(t 21)(Succ(t 20))))
 (app:derives G(row(t 20)(t 21)Tree[key a p q;RuleGraph.label RuleGraph.application a]))
 (occ:derives G(PhysicalOccurrence.occurs(t 20)(t 8)(key a p q)))
 (gap:derives G(Le(Succ(Succ(Succ lo)))hi))(size:derives G(Le hi(t 10)))
 (lower:derives G(Scheduled.digit t lo W))(upper:derives G(Scheduled.digit t hi z))
 (dn:derives G(row(t 0)(t 1)Natural[a 0;n]))(ds:derives G(row(t 0)(t 1)Natural[dd;Succ n]))
 (operand:Agreement.occurrence G t tags(a 0)(a 1)(a 7)arg)
 (family:FormationChoice.selected G t tags dd(binary GExtend(a 1)(a 4))(a 5)B i)
 (result:FormationChoice.selected G t tags(a 0)(a 1)(a 8)out j).
Local Notation goal := (Replay.agreement(t 0)(t 1)arg B out i j).
Theorem from_operator
 (prior:derives G(Reserve.typed W(a 0)(a 1)(binary TPi(a 4)(a 5))p)): derives G goal.
Proof.
 eapply(Prior.from_operator G W (a 0)(a 1)(a 4)(a 5)p _ prior).
 intros J f m R V H rank raw dim fit formed.
 pose proof(m _ app)as tree;rewrite fact_rename in tree;cbn [map]in tree;
  unfold ManuscriptFullCutFunding.Price.key in tree;rewrite Application.code_ren,CutClause.label_ren in tree.
 pose proof(m _ occ)as hit;rewrite PhysicalOccurrence.occurs_ren in hit;
  unfold ManuscriptFullCutFunding.Price.key in hit;rewrite Application.code_ren in hit.
 pose proof(m _ old)as src;rewrite model_rename in src.
 pose proof(m _ dn)as num;pose proof(m _ ds)as child;rewrite fact_rename in num,child.
 pose proof(m _ lower)as low;pose proof(m _ upper)as high;rewrite digit_ren in low,high.
 pose(fam:=Grade.selection_move _ _ _ _ _ _ _ _ _ _ m family);rewrite ArithmeticBinaryConstructors.binary_rename in fam.
 pose(room:=ManuscriptFullCutFunding.Root.depth_room J (rn f W) V (act f a)(rn f p)(rn f q)
  (transitive _ _ _ _ fit (ArithmeticTermTowerBounds.increasing 256 _ _))).
 unfold Replay.agreement;cbn[rename_formula];rewrite fact_rename.
 exact(Physical.from_tree J(act f t)(rn f tags)(act f a)(rn f p)(rn f q)rank(rn f lo)(rn f hi)(rn f W)R V H
  (rn f z)(rn f arg)(rn f B)(rn f i)(rn f out)(rn f j)(rn f dd)(rn f n)
  (Grade.trace_move _ _ _ _ _ m world)src tree hit(m _ gap)(m _ size)low high raw dim room formed num child
  (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m operand)fam(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m result)).
Qed.

Theorem from_ticket extra
 (ticket:derives G(Assembler.ticket 2 2442(Trace.template extra)(t 20)(t 21)z(codes[p;q])
  (RuleGraph.kids RuleGraph.application a)W)): derives G goal.
Proof.
 pose(fn:=tj(a 0)(a 1)(a 6)(binary TPi(a 4)(a 5))).
 pose(argj:=tj(a 0)(a 1)(a 7)(a 4)).
 pose(first:=Children.next G 1 (Trace.template extra)(t 20)(t 21)W p(codes[q])fn[argj](codes[p;q])
   (eq_reflexivity _ _)(and_right _ _ _(and_right _ _ _ ticket))).
 apply from_operator. exact(Trace.specialize G extra W p(a 0)(a 1)(a 6)(binary TPi(a 4)(a 5))(t 20)(t 21)
  (and_left _ _ _ ticket)(and_left _ _ _ first)(and_left _ _ _(and_right _ _ _ first))).
Qed.
End Application.
Print Assumptions from_operator.
Print Assumptions from_ticket.
