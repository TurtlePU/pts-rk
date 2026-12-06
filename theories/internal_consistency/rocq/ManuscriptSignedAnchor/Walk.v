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
Local Abbreviation t:=ManuscriptAnnotatedEquality.Query.trace.

From ManuscriptAnnotatedEquality Require Fold Client.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptSignedAnchor Require Entry.
(** Each induction result is used only at a physical descendant of the
    original root. A transitivity child may recover its measured midpoint
    from that position on the common trace. *)
Local Abbreviation pos e c:=(Entry.position(ManuscriptAnnotatedEquality.Query.trace e)c).
Definition schema:=Imp(pos(fun i=>Var(2+i))(Var 1)) ManuscriptAnnotatedEquality.Query.schema.
Lemma value e c j:result schema e c j=Imp(pos e c)(ManuscriptAnnotatedEquality.Query.task e c j).
Proof.
 change (Imp(subst_formula (args e c j)(pos(fun i=>Var(2+i))(Var 1)))(result ManuscriptAnnotatedEquality.Query.schema e c j)
   = Imp(pos e c)(ManuscriptAnnotatedEquality.Query.task e c j)).
 apply f_equal2;[unfold Entry.position;rewrite PhysicalOccurrence.occurs_sub;reflexivity|exact(ManuscriptAnnotatedEquality.Query.value e c j)]. Qed.
Lemma small:bounded schema.
Proof. apply bounded_imp;[apply PhysicalOccurrence.small|apply ManuscriptAnnotatedEquality.Query.small]. Qed.
Definition history e c:=before(property schema e)c.
Definition branch k:=forall G e c a cs,Fold.world G e->derives G(history e c)->derives G(pos e c)->
 derives G(Eq(pair_term(RuleGraph.label k a)(pair_term(RuleGraph.key k a)cs))c)->
 derives G(fact(e 1)(Succ(e 0))Children[cs;codes(RuleGraph.kids k a)])->
 derives G(RuleGraph.guard(e 0)(e 1)k a)->derives G(RuleGraph.tests k a)->
 derives G(ManuscriptAnnotatedEquality.Query.task e c(RuleGraph.label k a)).
Definition handlers:=forall k,8<=RuleGraph.rank k->branch k.
Lemma weaken G B e(w:Fold.world G e):Fold.world(B::G)e.
Proof. destruct w as [s r [entry span tags] raw six]. constructor;try assumption;try solve[apply under;assumption].
 constructor;apply under;assumption. Qed.
Lemma inspect (cases:handlers)G e c j(w:Fold.world G e)(h:derives G(history e c))(tree:derives G(source e c j)):
 derives G(result schema e c j).
Proof.
 eapply(CutClause.tree _ _ _ _ _ _ (Fold.old _ _ w)tree);intros k J f a cs m label root ls guards tests.
 rewrite result_rename;eapply ArithmeticSourceTreeInduction.retarget;[exact label|]. rewrite value.
 pose proof(m _ h)as ih;unfold history in ih;rewrite before_rename,property_rename in ih.
 destruct (Compare_dec.le_lt_dec 8(RuleGraph.rank k))as [signed|other].
 - apply imp_intro. eapply(cases k signed _ (act f e)_ a cs (weaken _ _ _(Fold.move _ _ _ _ m w)));[apply under;exact ih|apply here|apply under;exact root|apply under;exact ls|apply under;exact guards|apply under;exact tests].
 - apply imp_intro,under,Fold.nonsigned,other.
Qed.
Theorem run (cases:handlers)G e c j(w:Fold.world G e)(tree:derives G(source e c j))(located:derives G(pos e c)):derives G(ManuscriptAnnotatedEquality.Query.task e c j).
Proof.
 assert(all_keys:derives G(All(property schema e))).
 { apply ArithmeticStrongInduction.course_of_values;[apply property_bounded,small|].
   apply all_intro,imp_intro.
   match goal with |-derives (?B::?J) _=>assert(P:derives(B::J)(before(property schema(acted S e))(Var 0)))by
    (rewrite <-property_rename;apply here)end.
   pose proof(renaming _ _ S P)as prev;rewrite before_rename,property_rename in prev.
   apply all_intro,imp_intro,imp_intro.
   eapply(inspect cases _ (acted S(acted S e))(Var 1)(Var 0));[|do 2 apply under;exact prev|apply here].
   match type of P with derives ?I _=>apply(Fold.move I _ S(acted S e))end;[intros A d;do 2 apply under;apply renaming,d|].
   eapply(Fold.move G _ S e);[|exact w];intros A d;apply under;apply renaming,d. }
 pose proof(all_elim _ _ c all_keys)as at_c;rewrite property_inst in at_c.
 pose(got:=at_row _ _ _ _ _ at_c tree);rewrite value in got;exact(imp_elim _ _ _ got located).
Qed.
Theorem child G e c p j (past:derives G(history e c))(strict:derives G(Le(Succ p)c))
 (tree:derives G(source e p j))(located:derives G(pos e p)):derives G(ManuscriptAnnotatedEquality.Query.task e p j).
Proof. pose(got:=prior G schema e c p j past strict tree);rewrite value in got;exact(imp_elim _ _ _ got located). Qed.
Print Assumptions run.
Print Assumptions child.
