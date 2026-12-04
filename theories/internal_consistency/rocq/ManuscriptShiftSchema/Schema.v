(** Bounded observation on two selected proof codes. The offset parameters
    are quantified inside EA. The old proof key pays each increase in cutoff. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticInductionSyntax
 ArithmeticSubstitutionComposition ArithmeticClauseRenaming.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptFormationGraph Require ProductRows.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage.
From ManuscriptShiftNodes Require Space.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Definition edge (e:env) := ArithmeticOffsetShiftProgram.fact (e 24) (Succ(e 23)).
Definition tag e (source:bool) := if source then SubjectTags.row (Storage.ceiling(e 1))(e 21)
 else SubjectTags.row (Storage.ceiling(e 5))(e 22).
Definition bound (e:env) := Space.fields(e 1)(e 5).
Definition inputs e c j p y (v:env) :=
 And(Eq j(tj(v 0)(v 1)(v 2)(v 3)))(And(Eq y(tj(v 4)(v 5)(v 6)(v 7)))
 (And(tag e true c(v 10)(v 11))(And(tag e false p(v 12)(v 13))
 (And(edge e(v 8)(v 9)(v 2)(v 6))(And(Le(Add(v 8)c)(e 5))(Le(v 9)(e 5))))))).
Definition output e (v:env) := edge e(v 8)(v 9)(v 10)(v 12).
Definition failure e c j p y v := And(inputs e c j p y v)(Not(output e v)).
Definition template := failure (fun i=>Var(18+i))(Var 14)(Var 15)(Var 16)(Var 17)Var.
Definition contract e c j p y := Not(locals 14(bound e)template[c;j;p;y]e).
Definition K := contract (fun i=>Var(4+i))(Var 0)(Var 1)(Var 2)(Var 3).
Lemma bound_sub e f : st f(bound e)=bound(mapped(st f)e).
Proof. unfold bound,Space.fields;cbn [subst_term];rewrite !TagPackets.ceiling_sub;reflexivity. Qed.
Lemma failure_sub e c j p y v f : subst_formula f(failure e c j p y v)=
 failure(mapped(st f)e)(st f c)(st f j)(st f p)(st f y)(mapped(st f)v).
Proof. unfold failure,inputs,output,edge,tag,SubjectTags.row,ArithmeticOffsetShiftProgram.fact,Not;
 cbn [subst_formula];rewrite !ProductRows.tj_sub,!fact_subst;cbn [subst_term map];rewrite !TagPackets.ceiling_sub;reflexivity. Qed.
Lemma failure_at e c j p y v : RoundLogic.call template(front 14 v++[c;j;p;y])e=failure e c j p y v.
Proof. unfold template,RoundLogic.call;rewrite failure_sub;reflexivity. Qed.
Lemma contract_sub e c j p y f : subst_formula f(contract e c j p y)=
 contract(mapped(st f)e)(st f c)(st f j)(st f p)(st f y).
Proof. unfold contract,Not;cbn [subst_formula];rewrite locals_sub,bound_sub;reflexivity. Qed.
Lemma literal e c j p y : RoundLogic.call K[c;j;p;y]e=contract e c j p y.
Proof. unfold RoundLogic.call,K;rewrite contract_sub;reflexivity. Qed.
Lemma bounded_K : bounded K.
Proof. unfold K,contract,Not;apply bounded_imp;[apply locals_bounded|constructor].
 unfold template,failure,inputs,output,Not,tag,edge,SubjectTags.row,ArithmeticOffsetShiftProgram.fact.
 repeat first[apply fact_bounded|apply bounded_and|apply bounded_imp|constructor].
Qed.
Definition fits G e v:=forall i,i<14->derives G(Le(v i)(bound e)).
Theorem get G e c j p y v (known:derives G(RoundLogic.call K[c;j;p;y]e))(fit:fits G e v)
 (query:derives G(inputs e c j p y v)):derives G(output e v).
Proof.
 rewrite literal in known.
 eapply or_elim;[exact(classical G(output e v))|apply here|].
 apply false_elim. eapply imp_elim;[exact(under _ _ _ known)|].
 eapply(RoundLogic.introduce _ 14 _ _ _ _ v);[intros i hi;apply under,fit,hi|].
 rewrite failure_at. apply and_intro;[apply under,query|apply here].
Qed.
Theorem put G e c j p y
 (write:forall J f,mv G J f->forall v,fits J(act f e)v->
 derives J(inputs(act f e)(rn f c)(rn f j)(rn f p)(rn f y)v)->derives J(output(act f e)v)):
 derives G(RoundLogic.call K[c;j;p;y]e).
Proof.
 rewrite literal;apply imp_intro.
 eapply(RoundLogic.eliminate _ 14 _ _ _ _ _ (here G _));intros J f m v fit bad.
 cbn [map] in bad;rewrite failure_at in bad.
 assert(move:mv G J f)by(intros A H;apply m,under,H).
 eapply imp_elim;[exact(and_right _ _ _ bad)|].
 apply(write J f move v);[|exact(and_left _ _ _ bad)].
 intros i hi;pose proof(fit i hi)as h;unfold bound,Space.fields in h|-*;cbn[rename_term]in h;
 rewrite !TagPackets.ceiling_ren in h;exact h.
Qed.
Print Assumptions bounded_K.
Print Assumptions put.
Print Assumptions get.
