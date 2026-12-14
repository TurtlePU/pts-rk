(** Inspect the actual source tree under bounded course-of-values induction.
    Only the eight equality instructions can have a signed query. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedEquality Require Query Clock.
From ManuscriptFormationGraph Require CutClause RuleGraph.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptArithmeticDecoration Require TagInductionRules.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticStrongInduction ArithmeticTreeDeductions
 ArithmeticArgumentPruning ArithmeticSourcePremiseInduction ArithmeticSourceModelWitnesses ArithmeticInductionSyntax
 ArithmeticSourceTreeInduction ArithmeticTreeCodes.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Record world G(e:env):Type:=World{
 source_width:e 0=t e 20; source_table:e 1=t e 21;
 trace:Agreement.trace G(t e)(e 2);
 receiver:derives G(model(e 3)(e 4)(Succ(e 3)));
 six:derives G(TypingProgram.model(e 5)(e 4)(Succ(e 3))(e 6))
}.
Definition move G J f e (m:mv G J f)(w:world G e):world J(act f e).
Proof. destruct w as [s r [entry size tags] raw six0];constructor.
 - exact(f_equal(rn f)s).
 - exact(f_equal(rn f)r).
 - constructor;[pose proof(m _ entry)as h;rewrite TraceEntry.entry_ren in h;exact h|
     pose proof(m _ size)as h;rewrite TraceEntry.comparison_room_ren in h;exact h|
     pose proof(m _ tags)as h;rewrite TagInductionRules.model_ren in h;exact h].
 - pose proof(m _ raw)as h;rewrite model_rename in h;exact h.
 - pose proof(m _ six0)as h;rewrite TypingViews.model_ren in h;exact h.
Qed.
Definition old G e (w:world G e):derives G(model(e 0)(e 1)(Succ(e 0))).
Proof. destruct w as [s r a dst joint]. rewrite s,r;exact(and_left _ _ _(and_left _ _ _(Agreement.entry _ _ _ a))). Qed.
Definition history e c:=before(property Query.schema e)c.
Definition branch k:=forall G e c a cs,world G e->derives G(history e c)->
 derives G(Eq(pair_term(RuleGraph.label k a)(pair_term(RuleGraph.key k a)cs))c)->
 derives G(fact(e 1)(Succ(e 0))Children[cs;codes(RuleGraph.kids k a)])->
 derives G(RuleGraph.guard(e 0)(e 1)k a)->derives G(RuleGraph.tests k a)->
 derives G(Query.task e c(RuleGraph.label k a)).
Definition handlers:=forall k,8<=RuleGraph.rank k->branch k.
Lemma unsigned G e c tag s (bad:tag_number tag<>tag_number ERefl):derives G(Query.task e c(unary tag s)).
Proof. apply Query.put;intros J f v m fit has;apply false_elim.
 pose proof(and_left _ _ _ has)as wrong;rewrite ArithmeticArgumentPruning.unary_rename in wrong.
 eapply ArithmeticTreeDeductions.unary_distinct;[exact bad|exact wrong]. Qed.
Local Opaque Query.task.
Lemma nonsigned k (rank:RuleGraph.rank k<8) G e c a:derives G(Query.task e c(RuleGraph.label k a)).
Proof. destruct k;try solve[exfalso;clear -rank;cbn [RuleGraph.rank] in rank;lia].
 1-2:refine(unsigned G e c GEmpty _ _);discriminate.
 all:refine(unsigned G e c CVar _ _);discriminate. Qed.
Lemma inspect (cases:handlers)G e c j(w:world G e)(h:derives G(history e c))(tree:derives G(source e c j)):
 derives G(result Query.schema e c j).
Proof.
 eapply(CutClause.tree _ _ _ _ _ _ (old _ _ w)tree);intros k J f a cs m label root ls guards tests.
 rewrite result_rename;eapply ArithmeticSourceTreeInduction.retarget;[exact label|]. rewrite Query.value.
 pose proof(m _ h)as ih;unfold history in ih;rewrite before_rename,property_rename in ih.
 destruct (Compare_dec.le_lt_dec 8(RuleGraph.rank k))as [signed|other].
 - exact(cases k signed J(act f e)_ a cs(move _ _ _ _ m w)ih root ls guards tests).
 - apply nonsigned,other.
Qed.
Theorem run (cases:handlers)G e c j(w:world G e)(tree:derives G(source e c j)):derives G(Query.task e c j).
Proof.
 assert(all_keys:derives G(All(property Query.schema e))).
 { apply ArithmeticStrongInduction.course_of_values;[apply property_bounded,Query.small|].
   apply all_intro,imp_intro.
   match goal with |-derives (?B::?J) _=>assert(P:derives(B::J)(before(property Query.schema(acted S e))(Var 0)))by
    (rewrite <-property_rename;apply here)end.
   pose proof(renaming _ _ S P)as prev;rewrite before_rename,property_rename in prev.
   apply all_intro,imp_intro,imp_intro.
   eapply(inspect cases _ (acted S(acted S e))(Var 1)(Var 0));[|do 2 apply under;exact prev|apply here].
   match type of P with derives ?I _=>apply(move I _ S(acted S e))end;[intros A d;do 2 apply under;apply renaming,d|].
   eapply(move G _ S e);[|exact w];intros A d;apply under;apply renaming,d. }
 pose proof(all_elim _ _ c all_keys)as at_c;rewrite property_inst in at_c.
 pose(got:=at_row _ _ _ _ _ at_c tree);rewrite Query.value in got;exact got.
Qed.
Theorem child G e c p j (past:derives G(history e c))(strict:derives G(Le(Succ p)c))
 (tree:derives G(source e p j)):derives G(Query.task e p j).
Proof. pose(got:=prior G Query.schema e c p j past strict tree);rewrite Query.value in got;exact got. Qed.
Print Assumptions run.
Print Assumptions child.
