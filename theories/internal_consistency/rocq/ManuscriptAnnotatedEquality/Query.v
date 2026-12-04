(** Query at an original signed judgment. Each endpoint has its own measured
    typing and subject tag. The original source table occupies e0/e1, the
    tag table e2, the receivers e3..6, and the formation trace starts at e7. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedEquality Require Clock.
From ManuscriptFinalConv Require Evidence.
From ManuscriptUntaggedEquality Require Occurrence.
From ManuscriptPassSize Require SourcePhases SourceSlots TraceWindow.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptFormationGraph Require ProductRows.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticSourcePremiseInduction ArithmeticTypedVariable ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Definition trace(e:env)i:=e(7+i).
Local Abbreviation rr t op xs:=(fact(t 1)(Succ(t 0))op xs).
Definition side (t:env) tags d C s A p T l h:=
 And(rr t Tree[p;tj d C s T])(And(SubjectTags.row(Storage.ceiling(t 0))tags p A l)
 (And(Depth.tree(t 18)(t 19)p h)(Le h(t 8)))).
Definition limit(e:env):=Add(Add(trace e 0)(Storage.ceiling(trace e 0)))(Add(trace e 8)(Add(e 5)(e 0))).
Definition inputs e c j(v:env):=let t:=trace e in
 And(Eq j(ej(v 0)(v 1)(v 2)(v 3)(v 4)))
 (And(rr t Natural[v 0;v 5])(And(Le c(t 8))(And(Clock.mark t c(v 16))
 (And(Le(v 16)(e 3))(And(Le(v 16)(e 5))
 (And(side t(e 2)(v 0)(v 1)(v 2)(v 6)(v 8)(v 9)(v 10)(v 11))
 (side t(e 2)(v 0)(v 1)(v 3)(v 7)(v 12)(v 13)(v 14)(v 15)))))))).
Definition output(e v:env):=Evidence.packet(e 5)(e 6)(v 16)(v 5)(v 6)(v 7).
Definition failure e c j v:=And(inputs e c j v)(Not(output e v)).
Definition matrix:=failure(fun i=>Var(19+i))(Var 17)(Var 18)Var.
Definition task e c j:=Not(locals 17(limit e)matrix[c;j]e).
Definition schema:=task(fun i=>Var(2+i))(Var 1)(Var 0).
Lemma limit_sub e s:st s(limit e)=limit(mapped(st s)e).
Proof. unfold limit;cbn [subst_term];rewrite TagPackets.ceiling_sub;reflexivity. Qed.
Lemma side_sub t tags d C s A p T l h f:subst_formula f(side t tags d C s A p T l h)=
 side(mapped(st f)t)(st f tags)(st f d)(st f C)(st f s)(st f A)(st f p)(st f T)(st f l)(st f h).
Proof. unfold side,Depth.tree,Depth.row,SubjectTags.row;cbn[subst_formula];rewrite !fact_subst;
 cbn [map subst_term];rewrite ProductRows.tj_sub,TagPackets.ceiling_sub;reflexivity. Qed.
Lemma mark_sub t p z s:subst_formula s(Clock.mark t p z)=Clock.mark(mapped(st s)t)(st s p)(st s z).
Proof. unfold Clock.mark;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst.
 unfold Conversion.index,ComparisonQuery.pos;cbn [subst_term];rewrite Occurrence.pos_sub,ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma failure_sub e c j v f:subst_formula f(failure e c j v)=
 failure(mapped(st f)e)(st f c)(st f j)(mapped(st f)v).
Proof. unfold failure,inputs,output,Not;cbn [subst_formula];rewrite !side_sub,mark_sub,Evidence.applied,fact_subst.
 unfold ej;rewrite ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma matrix_at e c j v:RoundLogic.call matrix(front 17 v++[c;j])e=failure e c j v.
Proof. unfold matrix,RoundLogic.call;rewrite failure_sub;reflexivity. Qed.
Lemma task_sub e c j s:subst_formula s(task e c j)=task(mapped(st s)e)(st s c)(st s j).
Proof. unfold task,Not;cbn[subst_formula];rewrite locals_sub,limit_sub;reflexivity. Qed.
Lemma value e c j:ArithmeticSourcePremiseInduction.result schema e c j=task e c j.
Proof. unfold schema,ArithmeticSourcePremiseInduction.result;rewrite task_sub;reflexivity. Qed.
Lemma small:bounded schema.
Proof. unfold schema,task,Not;apply bounded_imp;[apply locals_bounded|constructor].
 unfold matrix,failure,inputs,side,output,Depth.tree,Depth.row,SubjectTags.row,Not,Clock.mark.
 repeat first[apply bounded_and|apply bounded_imp|apply Evidence.small|apply ArithmeticBoundedDigits.digit_bounded|apply fact_bounded|constructor].
Qed.
Definition fits G e(v:env):=forall i,i<17->derives G(Le(v i)(limit e)).
Theorem read G e c j v (known:derives G(task e c j))(fit:fits G e v)
 (query:derives G(inputs e c j v)):derives G(output e v).
Proof.
 eapply or_elim;[exact(classical G(output e v))|apply here|].
 apply false_elim. eapply imp_elim;[exact(under _ _ _ known)|].
 eapply(RoundLogic.introduce _ 17 _ _ _ _ v);[intros i hi;apply under,fit,hi|].
 rewrite matrix_at;apply and_intro;[apply under,query|apply here].
Qed.
Theorem put G e c j
 (use:forall J f,mv G J f->forall v,fits J(act f e)v->
 derives J(inputs(act f e)(rn f c)(rn f j)v)->derives J(output(act f e)v)):derives G(task e c j).
Proof.
 apply imp_intro. eapply(RoundLogic.eliminate _ 17 _ _ _ _ _(here G _));intros J f m v fit bad.
 cbn[map]in bad;rewrite matrix_at in bad.
 assert(move:mv G J f)by(intros A H;apply m,under,H).
 eapply imp_elim;[exact(and_right _ _ _ bad)|].
 apply(use J f move v);[|exact(and_left _ _ _ bad)].
 intros i hi;pose proof(fit i hi)as h;unfold limit in h|-*;cbn[rename_term]in h;rewrite TagPackets.ceiling_ren in h;exact h.
Qed.
Print Assumptions small.
Print Assumptions read.
Print Assumptions put.
