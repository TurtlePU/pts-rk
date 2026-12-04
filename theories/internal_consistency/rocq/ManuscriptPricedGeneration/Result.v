(** Bounded physical generation packet. Witness slots, in order, are the
    principal family, its two decoded grades, the body key, the domain
    erasures and their proof, the codomain erasures and their proof. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTypedVariable ArithmeticContextInsertionSyntax
 ArithmeticSourceModelWitnesses ArithmeticTypedSourceApplicationRules ArithmeticCallBounds ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptHitCommon Require Edge.
From ManuscriptArithmeticTyping Require TypingRows.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedGeneration Require Domain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation paired:=CertificateLabels.paired.
Definition args(e a:env)U H K h g:=[U;H;K;e 6;e 7;e 8;e 10;e 11;e 14;e 12;e 13;
 a 0;a 1;a 4;a 5;a 6;a 7;a 8;a 9;a 10;a 11;h;g].
Definition written(p v:env):=Domain.key(p 15)(p 6)(p 20)(v 6).
Definition body(p v:env):=paired(p 0)(p 2)(p 0)(p 1)(Succ(p 3))(TypingProgram.extend(p 4)(p 6))(TypingProgram.extend(p 5)(v 1))
 (v 3)(p 7)(p 8)(v 0)(v 2).
Definition operand(p v:env):=paired(p 0)(p 2)(p 0)(p 1)(p 3)(p 4)(p 5)(written p v)(p 11)(p 12)(p 6)(v 1).
Definition rows(p v:env):=fold_right And(Eq Zero Zero)
 [body p v;operand p v; Eq(p 9)(p 13);Eq(p 10)(p 14);Eq(p 17)(v 1);Eq(p 18)(v 2);
 Le(Succ(v 3))(p 19);Le(v 3)(Q(p 21));Le(written p v)(Q(Domain.height(Add(p 21)(p 22))));
 Le(v 6)(Q(p 22));Le(v 9)(Q(p 22));
 Edge.code(p 0)(p 1)(p 3)(p 6)(v 4);Edge.code(p 0)(p 1)(p 3)(p 15)(v 5);
 Edge.tree(p 0)(p 1)(p 3)(v 6)(v 4)(v 5);
 Edge.code(p 0)(p 1)(Succ(p 3))(v 0)(v 7);Edge.code(p 0)(p 1)(Succ(p 3))(p 16)(v 8);
 Edge.tree(p 0)(p 1)(Succ(p 3))(v 9)(v 7)(v 8);Le(v 0)(Q(p 21))].
Definition template:=rows(fun i=>Var(10+i))Var.
Definition result e a U H K h g:=locals 10 U template(args e a U H K h g)(fun _=>Zero).
Lemma result_ren e a U H K h g f:rename_formula f(result e a U H K h g)=
 result(mapped(rn f)e)(mapped(rn f)a)(rn f U)(rn f H)(rn f K)(rn f h)(rn f g).
Proof. unfold result;rewrite locals_ren;reflexivity. Qed.
Lemma exact_fields p v s:RoundLogic.call template(front 10 v++p)s=rows(fields p s)v.
Proof.
 unfold RoundLogic.call,template,rows,body,operand,paired,written,Domain.key,CertificateJoin.conversion_code,
  TypingProgram.extend,TypingProgram.node,GradeInduction.typed,CertificateLabels.row,Edge.code,Edge.tree.
 cbn [fold_right subst_formula];rewrite !fact_subst;cbn [map].
 rewrite !ArithmeticTypedVariable.unary_subst,!TypingRows.codes_sub;cbn [map].
 rewrite ?ArithmeticContextInsertionSyntax.binary_subst,?ArithmeticTypedVariable.unary_subst;reflexivity.
Qed.
Theorem put G e a U H K h g v
 (fits:forall i,i<10->derives G(Le(v i)U))
 (row:derives G(rows(fields(args e a U H K h g)(fun _=>Zero))v)):
 derives G(result e a U H K h g).
Proof. apply(introduce G 10 U template(args e a U H K h g)(fun _=>Zero)v fits);rewrite exact_fields;exact row. Qed.
Theorem read G e a U H K h g Z (known:derives G(result e a U H K h g))
 (use:forall J f,moves G J f->forall v,derives J(rows(fields(args(mapped(rn f)e)(mapped(rn f)a)(rn f U)(rn f H)(rn f K)
 (rn f h)(rn f g))(fun _=>Zero))v)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(eliminate _ _ _ _ _ _ _ known);intros J f m v fits data;rewrite exact_fields in data;exact(use _ _ m v data). Qed.
Print Assumptions read.
