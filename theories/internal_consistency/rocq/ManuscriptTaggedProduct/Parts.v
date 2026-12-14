(** The two rank codes and tag wires of the physical product, including
    both actual original child formations. The cap is the initial proof code. *)
From Stdlib Require Import List Lia.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptFormationGraph Require ProductRows.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticTypedSourceApplicationRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation sub:=subst_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation rr e q xs:=(fact(e 1)(Succ(e 0))q xs).
Local Abbreviation tg e:= (SubjectTags.row(Storage.ceiling(e 0))(e 2)).
(** e = raw width, raw table, tags, depth, context, domain, body, full,
    labels, root code. w = successor numeral, depth, rank codes, decoded
    ranks, original child codes and the two pairs of child tagger outputs. *)
Definition data (e w:env):=ArithmeticClauseInvariant.formulas
 [Eq(e 7)(TypingProgram.prod(w 2)(w 3)(w 8)(w 10)); Eq(e 8)SubjectTags.zero_sort;
 rr e Natural[e 3;w 1];rr e Natural[w 0;Succ(w 1)];
 rr e Natural[w 2;w 4];rr e Natural[w 3;w 5];
 rr e Tree[w 6;tj(e 3)(e 4)(e 5)(U(w 2))];
 rr e Tree[w 7;tj(w 0)(ext(e 4)(e 5))(e 6)(U(w 3))];
 tg e(w 6)(w 8)(w 9);tg e(w 7)(w 10)(w 11);
 Le(Succ(w 6))(e 9);Le(Succ(w 7))(e 9)].
Definition base:=data(fun i=>Var(12+i))Var.
Definition result (e:env):=RoundLogic.locals 12(Storage.ceiling(e 0))base [] e.
Lemma data_sub e w s:subst_formula s(data e w)=data(RoundLogic.mapped(sub s)e)(RoundLogic.mapped(sub s)w).
Proof. unfold data,SubjectTags.row;cbn [ArithmeticClauseInvariant.formulas subst_formula].
 rewrite !fact_subst;cbn [map subst_term];rewrite !TagPackets.ceiling_sub.
 unfold TypingProgram.prod,TypingProgram.ap,TypingProgram.sort.
 rewrite !ProductRows.tj_sub,!ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma body e w:RoundLogic.call base(RoundLogic.front 12 w)e=data e w.
Proof. unfold RoundLogic.call,base;rewrite data_sub;reflexivity. Qed.
Lemma substed e s:subst_formula s(result e)=result(RoundLogic.mapped(sub s)e).
Proof. unfold result;rewrite RoundLogic.locals_sub,TagPackets.ceiling_sub;reflexivity. Qed.
Lemma moved e f:rename_formula f(result e)=result(act f e).
Proof. unfold result;rewrite RoundLogic.locals_ren,TagPackets.ceiling_ren;reflexivity. Qed.
Lemma small e:bounded(result e).
Proof. apply RoundLogic.locals_bounded;unfold base,data,SubjectTags.row;cbn[ArithmeticClauseInvariant.formulas];
 repeat first[apply fact_bounded|apply bounded_and|constructor]. Qed.
Theorem put G e w (fit:forall i,i<12->derives G(Le(w i)(Storage.ceiling(e 0))))
 (rows:derives G(data e w)):derives G(result e).
Proof. eapply RoundLogic.introduce;[exact fit|rewrite app_nil_r,body;exact rows]. Qed.
Theorem read G e Z (p:derives G(result e))
 (use:forall J f w,mv G J f->derives J(data(act f e)w)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 12 _ base [] e _ p);intros J f m w fit rows.
 cbn[map]in rows;rewrite app_nil_r,body in rows;exact(use _ _ w m rows). Qed.
