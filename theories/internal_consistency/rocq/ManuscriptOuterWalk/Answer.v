(** The four witnesses share one receiving six table and the original source key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPositiveRouting Require HitTyping.
From ManuscriptHitCommon Require Edge.
From ManuscriptPassCertificateCost Require Composition.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).

Definition rows (e:env) n D E old s x y T g q l r ep :=
 And(HitTyping.pair e n D E q x y T g)
 (And(Edge.rows(e 6)(e 7)n s x l r ep)
 (And(Composition.ticket(e 20)old q)(Composition.ticket(e 20)old ep))).
Definition template:=rows(fun i=>Var(13+i))(Var 4)(Var 5)(Var 6)(Var 7)(Var 8)
 (Var 9)(Var 10)(Var 11)(Var 12)(Var 0)(Var 1)(Var 2)(Var 3).
Definition result (e:env) n D E old s x y T g :=
 locals 4(e 6)template[n;D;E;old;s;x;y;T;g]e.

Lemma literal e n D E old s x y T g q l r ep:
 call template[q;l;r;ep;n;D;E;old;s;x;y;T;g]e=rows e n D E old s x y T g q l r ep.
Proof.
 unfold call,template,rows,HitTyping.pair,CertificateLabels.paired,CertificateLabels.row,
   GradeInduction.typed,Edge.rows,Edge.code,Edge.tree;cbn [subst_formula];rewrite !fact_subst;reflexivity.
Qed.
Lemma result_sub e n D E old s x y T g f:
 subst_formula f(result e n D E old s x y T g)=result(mapped(subst_term f)e)(subst_term f n)
 (subst_term f D)(subst_term f E)(subst_term f old)(subst_term f s)(subst_term f x)
 (subst_term f y)(subst_term f T)(subst_term f g).
Proof. unfold result;rewrite locals_sub;reflexivity. Qed.
Lemma result_ren e n D E old s x y T g f:
 rename_formula f(result e n D E old s x y T g)=result(act f e)(rn f n)(rn f D)(rn f E)
 (rn f old)(rn f s)(rn f x)(rn f y)(rn f T)(rn f g).
Proof. unfold result;rewrite locals_ren;reflexivity. Qed.
Lemma small e n D E old s x y T g:bounded(result e n D E old s x y T g).
Proof.
 apply locals_bounded;unfold template,rows,HitTyping.pair,CertificateLabels.paired,Edge.rows;
 repeat first[apply fact_bounded|apply bounded_le|apply bounded_and].
Qed.
Theorem put G e n D E old s x y T g q l r ep
 (data:derives G(rows e n D E old s x y T g q l r ep)):derives G(result e n D E old s x y T g).
Proof.
 pose(edge:=and_left _ _ _(and_right _ _ _ data)).
 eapply(introduce G 4(e 6)template _ e (fun i=>nth i[q;l;r;ep]Zero)).
 - intros [|[|[|[|i]]]] hi;try lia.
   + exact(Workspace.field _ _ _ _ _ 3(and_left _ _ _(and_left _ _ _ data))).
   + exact(Workspace.field _ _ _ _ _ 2(and_left _ _ _ edge)).
   + exact(Workspace.field _ _ _ _ _ 2(and_left _ _ _(and_right _ _ _ edge))).
   + exact(Workspace.field _ _ _ _ _ 1(and_right _ _ _(and_right _ _ _ edge))).
 - change(derives G(call template[q;l;r;ep;n;D;E;old;s;x;y;T;g]e));rewrite literal;exact data.
Qed.
Theorem read G e n D E old s x y T g Z (has:derives G(result e n D E old s x y T g))
 (use:forall J f,TypingViews.moves G J f->forall q l r ep,
   derives J(rows(act f e)(rn f n)(rn f D)(rn f E)(rn f old)(rn f s)(rn f x)(rn f y)
     (rn f T)(rn f g)q l r ep)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(eliminate _ _ _ _ _ _ _ has);intros J f m v fit data.
 cbn [front seq map List.app] in data;rewrite literal in data;exact(use _ _ m _ _ _ _ data).
Qed.
Print Assumptions put.
Print Assumptions read.
