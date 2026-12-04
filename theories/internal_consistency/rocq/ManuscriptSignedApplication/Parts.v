(** The endpoint proof can contain any number of typing conversions. At its
    application we retain both measured children and the literal full wires. *)
From Stdlib Require Import List Lia.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptFormationGraph Require ProductRows Children.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation st:=subst_term.
Local Abbreviation mapped:=RoundLogic.mapped.
Local Abbreviation ap:=(binary TApp).
Definition one (e:env) s p T x l:=And(fact(e 1)(Succ(e 0))Tree[p;tj(e 3)(e 4)s T])
 (And(SubjectTags.row(Storage.ceiling(e 0))(e 2)p x l)(DepthView.below(e 9)(e 10)p(Succ(e 11)))).
Definition data(e w:env):=And(one e(e 5)(w 0)(w 1)(w 2)(w 3))
 (And(one e(e 6)(w 4)(w 5)(w 6)(w 7))(Eq(ap(w 2)(w 6))(e 7))).
Definition template:=data(fun i=>Var(8+i))Var.
Definition result(e:env):=RoundLogic.locals 8(Storage.ceiling(e 0))template [] e.
Lemma one_sub e s p T x l f:subst_formula f(one e s p T x l)=
 one(mapped(st f)e)(st f s)(st f p)(st f T)(st f x)(st f l).
Proof. unfold one,SubjectTags.row;cbn [subst_formula];rewrite !fact_subst,ProductRows.below_sub;
 cbn [map st];rewrite ProductRows.tj_sub,TagPackets.ceiling_sub;reflexivity. Qed.
Lemma data_sub e w f:subst_formula f(data e w)=data(mapped(st f)e)(mapped(st f)w).
Proof. unfold data;cbn [subst_formula];rewrite !one_sub,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma layout e w:RoundLogic.call template(RoundLogic.front 8 w)e=data e w.
Proof. unfold template,RoundLogic.call;rewrite data_sub;reflexivity. Qed.
Lemma moved e f:rename_formula f(result e)=result(act f e).
Proof. unfold result;rewrite RoundLogic.locals_ren,TagPackets.ceiling_ren;reflexivity. Qed.
Lemma applied e f:subst_formula f(result e)=result(mapped(st f)e).
Proof. unfold result;rewrite RoundLogic.locals_sub,TagPackets.ceiling_sub;reflexivity. Qed.
Lemma small e:bounded(result e).
Proof. apply RoundLogic.locals_bounded;unfold template,data,one,DepthView.below,Depth.tree,Depth.row,SubjectTags.row;
 repeat first[apply bounded_and|apply fact_bounded|apply bounded_ex|constructor]. Qed.
Theorem put G e w (fit:forall i,i<8->derives G(Le(w i)(Storage.ceiling(e 0))))(rows:derives G(data e w)):
 derives G(result e).
Proof. eapply RoundLogic.introduce;[exact fit|rewrite app_nil_r,layout;exact rows]. Qed.
Theorem read G e Z (has:derives G(result e))(use:forall J f,mv G J f->forall w,
 derives J(data(act f e)w)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 8 _ template [] e _ has);intros J f m w fit r;cbn [map]in r;
 rewrite app_nil_r,layout in r;exact(use _ _ m w r). Qed.
