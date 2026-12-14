(** The only typing service requested by cap descent at a positive root.
    The original principal application, its two certified children and
    its post-child decision are all part of the request. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveDescent Require Import Nodes.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptDegreeDescent Require Import DegreeCaps.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticPass Require DegreeProgram PassRows Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition receiving(e:env):=And(ready(e 0)(e 1)(e 2)(e 3)(e 4))
 (And(DegreeProgram.table(e 2)(e 2)(e 3)(e 5))(And(TypingProgram.model(e 6)(e 3)(Succ(e 2))(e 7))
 (And(CertificateLabels.model(e 8)(e 9))(And(Le(e 6)(e 0))(Le(e 8)(e 0)))))).
Definition inputs(e:env):=And(ArithmeticCheckerFacts.model(e 10)(e 11)(Succ(e 10)))
 (And(TypingProgram.model(e 12)(e 11)(Succ(e 10))(e 13))(And(CertificateLabels.model(e 14)(e 15))
 (And(ArithmeticCheckerFacts.model(e 18)(e 19)(Succ(e 18)))(DegreeProgram.table(e 16)(e 18)(e 19)(e 17))))).
Definition widths(e:env):=And(Le(e 10)(e 2))(And(Le(e 12)(e 6))(And(Le(e 14)(e 8))
 (And(Le(e 16)(e 2))(Le(e 18)(e 2))))).
Definition models(e:env):=And(receiving e)(And(inputs e)(widths e)).
Lemma models_sub e:subst_formula e(models Var)=models e.
Proof. unfold models,receiving,inputs,widths,DegreeProgram.table,TypingProgram.model,CertificateLabels.model;cbn [subst_formula];
 rewrite ready_sub,!ArithmeticHornModelSubstitution.original_model_subst,!ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma models_ren e f:rename_formula f(models e)=models(act f e).
Proof. rewrite <-(models_sub e),ArithmeticFormulaActions.rename_subst_formula,models_sub;reflexivity. Qed.
Definition pair e n D E:=CertificateLabels.paired(e 8)(e 9)(e 6)(e 7)n D E.
Definition incoming e n D E:=CertificateLabels.paired(e 14)(e 15)(e 12)(e 13)n D E.
Definition pass e:=DegreeProgram.pass(e 16)(e 17)(Succ(e 4)).
Definition link e:=DegreeProgram.link(e 16)(e 17)(Succ(e 4)).
Definition product(a:env):=prod(a 3)(a 4)(a 5)(a 6).
Definition app_cert(a:env):=node CApplication[a 3;a 4;a 5;a 6;a 7;a 8;a 9;a 10].
Record site G e a h v F L U N x y cf cu c:Type:={
 whole:derives G(incoming e(a 0)(a 1)(a 2)(app_cert a)(ap(a 7)(a 8))(ap h v)(a 14)(a 12));
 operator:derives G(incoming e(a 0)(a 1)(a 2)(a 9)(a 7)h(product a)(a 13));
 operand:derives G(incoming e(a 0)(a 1)(a 2)(a 10)(a 8)v(a 5)(a 11));
 original:TypingViews.premises G(e 11)(Succ(e 10))(TypingProgram.original elim_app a);
 entire_pass:derives G(pass e(ap(a 7)(a 8))(ap h v)x y c);
 operator_pass:derives G(pass e(a 7)h F L cf);
 operand_pass:derives G(pass e(a 8)v U N cu);
 fired:derives G(link e F L U N x y(Succ Zero))
}.
Definition three e n D E F L U N x y T A B rank i j cf cu cy:=
 And(pair e n D E cf F L T rank)(And(pair e n D E cu U N A i)(pair e n D E cy x y B j)).
Definition template:=three(fun i=>Var(18+i))(Var 4)(Var 5)(Var 6)(Var 7)(Var 8)(Var 9)(Var 10)(Var 11)(Var 12)
 (Var 13)(Var 14)(Var 3)(Var 15)(Var 16)(Var 17)(Var 0)(Var 1)(Var 2).
Definition packet e a F L U N x y:=RoundLogic.locals 4(e 6)template
 [a 0;a 1;a 2;F;L;U;N;x;y;product a;a 5;a 13;a 11;a 12]e.
Definition service (funding:formula):=forall G e a h v F L U N x y cf cu c,derives G(subst_formula e funding)->
 derives G(models e)->site G e a h v F L U N x y cf cu c->derives G(packet e a F L U N x y).
Lemma literal e n D E F L U N x y T A B rank i j cf cu cy:
 RoundLogic.call template[cf;cu;cy;B;n;D;E;F;L;U;N;x;y;T;A;rank;i;j]e=
 three e n D E F L U N x y T A B rank i j cf cu cy.
Proof. unfold RoundLogic.call,template,three,pair,CertificateLabels.paired,CertificateLabels.row,typed;
 cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma put G e a F L U N x y cf cu cy B
 (P:derives G(three e(a 0)(a 1)(a 2)F L U N x y(product a)(a 5)B(a 13)(a 11)(a 12)cf cu cy)):
 derives G(packet e a F L U N x y).
Proof.
 eapply(RoundLogic.introduce _ 4 _ template _ _ (fun idx=>nth idx[cf;cu;cy;B]Zero)).
 - intros [|[|[|[|n]]]]lim;try lia;
 first[exact(Workspace.field _ _ _ _ _ 3(and_left _ _ _(and_left _ _ _ P)))|exact(Workspace.field _ _ _ _ _ 3(and_left _ _ _(and_left _ _ _(and_right _ _ _ P))))|
 exact(Workspace.field _ _ _ _ _ 3(and_left _ _ _(and_right _ _ _(and_right _ _ _ P))))|exact(Workspace.field _ _ _ _ _ 5(and_left _ _ _(and_right _ _ _(and_right _ _ _ P))))].
 - change(derives G(RoundLogic.call template[cf;cu;cy;B;a 0;a 1;a 2;F;L;U;N;x;y;product a;a 5;a 13;a 11;a 12]e));rewrite literal;exact P.
Qed.
Lemma open_packet G e a F L U N x y Z (P:derives G(packet e a F L U N x y))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall cf cu cy B,
 derives J(three(act f e)(rn f(a 0))(rn f(a 1))(rn f(a 2))(rn f F)(rn f L)(rn f U)(rn f N)(rn f x)(rn f y)
 (rn f(product a))(rn f(a 5))B(rn f(a 13))(rn f(a 11))(rn f(a 12))cf cu cy)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 4 _ _ _ _ _ P);intros J f m p bounds H.
 cbn [RoundLogic.front seq map List.app]in H;rewrite literal in H;exact(use _ _ m _ _ _ _ H). Qed.
Print Assumptions put.
Print Assumptions open_packet.
