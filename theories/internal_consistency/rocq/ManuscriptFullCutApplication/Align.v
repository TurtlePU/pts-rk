(** Read the replayed proof before comparing it with the application's
    independently chosen result formation on the original trace. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticModelCarrier ArithmeticCallArguments.
From ManuscriptFullCutApplication Require Compare.
From ManuscriptFullCutRoot Require Answer.
From ManuscriptFullCutObserver Require Schema.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptShiftChoice Require Grade.
From ManuscriptFormationHeight Require Depth.
From ManuscriptLookupFull Require Rows.
From ManuscriptHeightEquality Require Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).

Theorem at_root G t tags (e:env) y n g q h k u lu c hf v b lb cap arg body i out j
 (world:Agreement.trace G t tags)(old:derives G(model(e 1)(e 2)(Succ(e 1))))
 (raw:derives G(model(e 5)(e 6)(Succ(e 5))))(height:derives G(Depth.model(e 3)(e 4)))
 (ws:le G(e 1)(t 0))(qs:le G(e 5)(t 0))(vs:le G(e 3)(t 18))
 (uc:le G k(t 8))(bc:le G v(t 8))(yc:le G cap(t 8))
 (dn:derives G(row(e 1)(e 2)Natural[e 12;n]))(sn:derives G(row(e 1)(e 2)Natural[e 15;Succ n]))
 (gr:derives G(row(e 1)(e 2)Natural[e 18;g]))
 (operand:derives G(Rows.rows(e 1)(e 2)(e 3)(e 4)(tj(e 12)(e 13)(e 16)(e 14))k q h(e 21)u lu))
 (family:derives G(Rows.rows(e 1)(e 2)(e 3)(e 4)(CutCodomain.old e)v c hf(e 21)b lb))
 (result:derives G(Answer.result e(CutCodomain.dest e y)cap u b))
 (op:Agreement.occurrence G t tags(e 12)(e 13)(e 16)arg)
 (fam:FormationChoice.selected G t tags(e 15)(ext(e 13)(e 14))(e 17)body i)
 (chosen:FormationChoice.selected G t tags(e 12)(e 13)y out j):
 derives G(And(ManuscriptFullCutObserver.Schema.cut e Zero arg body out)(Eq i j)).
Proof.
 pose(before:=Compare.inputs G t tags(e 1)(e 2)(e 3)(e 4)(e 21)(e 12)(e 13)(e 16)(e 14)
   (e 15)(e 17)(e 18)g n q h k u lu c hf v b lb arg body i
   world old height ws vs uc bc dn sn gr operand family op fam).
 pose(big:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
 pose(copy:=fun o xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ o xs ws old big).
 eapply(Answer.read _ _ _ _ _ _ _ result);intros J f m p ht x marks rows edge.
 pose(tr:=Grade.trace_move _ _ _ _ _ m world). pose(choice:=Grade.selection_move _ _ _ _ _ _ _ _ _ _ m chosen).
 pose proof(m _ raw)as dst;rewrite model_rename in dst.
 pose proof(m _ height)as md;rewrite Depth.model_ren in md.
 pose proof(m _ (copy _ _ dn))as num;pose proof(m _ (copy _ _ gr))as grade;rewrite fact_rename in num,grade.
 unfold CutCodomain.dest in rows;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in rows.
 pose(agree:=Grade.at_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr dst md(m _ qs)(m _ vs)(m _ yc)grade num rows choice).
 pose proof(m _ before)as align.
 cbn [rename_formula]in align|-*. unfold ManuscriptFullCutObserver.Schema.cut;rewrite fact_rename.
 apply and_intro.
 - eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|exact(and_left _ _ _ align)|exact(and_left _ _ _(and_right _ _ _ align))|
   exact(and_left _ _ _ agree)|exact edge].
 - exact(ArithmeticEquality.transitivity _ _ _ _ (ArithmeticEquality.symmetry _ _ _(and_right _ _ _(and_right _ _ _ align)))(and_right _ _ _ agree)).
Qed.
Print Assumptions at_root.
