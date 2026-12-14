(** The three witnesses are a written certificate and its two shifted
    endpoints. A scoped-term ticket only uses its first endpoint. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageSelection ArithmeticInductionSyntax ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptSignedShift Require Export ScopedShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Inductive kind:=Scoped|Step|Signed.
Record job:=Job {mode:kind; depth:term; key:term; left:term; right:term; cut:term}.
Definition act (g:term->term) j:=Job(mode j)(g(depth j))(g(key j))(g(left j))(g(right j))(g(cut j)).
Definition op b:=match b with Signed=>Tree|_=>Context end.
Definition point (a:env) j (w:env):=let X:=a 6 in let P:=a 7 in
 let n:=depth j in let k:=cut j in let sx:=graph X P k(left j)(w 1) in
 match mode j with Scoped=>And sx(scope X P(Succ n)(w 1))|b=>And(Le(w 0)(bound(key j)))
 (And sx(And(graph X P k(right j)(w 2))(raw(a 10)(a 11)(op b)[Succ n;w 0;w 1;w 2])))end.
Definition matrix b:=point(fun i=>Var(8+i))(Job b(Var 3)(Var 4)(Var 5)(Var 6)(Var 7))Var.
Definition ticket a j:=locals 3 (a 6)(matrix(mode j))[depth j;key j;left j;right j;cut j]a.
Lemma point_sub a j w f:subst_formula f(point a j w)=point(mapped(st f)a)(act(st f)j)(mapped(st f)w).
Proof. destruct j as [[| |] n d s t k];unfold point,act,graph,scope,raw;cbn [mode depth key left right cut subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma point_ren a j w f:rename_formula f(point a j w)=point(mapped(rn f)a)(act(rn f)j)(mapped(rn f)w).
Proof. destruct j as [[| |] n d s t k];unfold point,act,graph,scope,raw;cbn [mode depth key left right cut rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma at_matrix a j w:RoundLogic.call(matrix(mode j))(front 3 w++[depth j;key j;left j;right j;cut j])a=point a j w.
Proof. unfold RoundLogic.call,matrix;rewrite point_sub;destruct j as [[| |] n d s t k];reflexivity. Qed.
Lemma ticket_sub a j f:subst_formula f(ticket a j)=ticket(mapped(st f)a)(act(st f)j).
Proof. unfold ticket;rewrite locals_sub;destruct j;reflexivity. Qed.
Lemma ticket_ren a j f:rename_formula f(ticket a j)=ticket(mapped(rn f)a)(act(rn f)j).
Proof. unfold ticket;rewrite locals_ren;destruct j;reflexivity. Qed.
Lemma small a j:bounded(ticket a j).
Proof. apply locals_bounded;destruct j as [[| |] n d s t k];cbn [matrix point mode];
 repeat first[apply fact_bounded|apply bounded_and|constructor]. Qed.
Lemma pack G a j w (B:forall i,i<3->derives G(Le(w i)(a 6)))(D:derives G(point a j w)):derives G(ticket a j).
Proof. apply(introduce _ _ _ _ _ _ w B);rewrite at_matrix;exact D. Qed.
Lemma use G a j Z (D:derives G(ticket a j))
 (go:forall J f,TypingViews.moves G J f->forall w,(forall i,i<3->derives J(Le(w i)(rn f(a 6))))->derives J(point(mapped(rn f)a)(act(rn f)j)w)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(eliminate _ _ _ _ _ _ _ D);intros J f m w B H;apply(go J f m w B).
 cbn[map] in H;change(derives J(RoundLogic.call(matrix(mode(act(rn f)j)))(front 3 w++
 [depth(act(rn f)j);key(act(rn f)j);left(act(rn f)j);right(act(rn f)j);cut(act(rn f)j)])(mapped(rn f)a)))in H.
 rewrite at_matrix in H;exact H. Qed.
Definition scoped n k t:=Job Scoped n Zero t Zero k.
Lemma term_ticket G a n k t(F:derives G(setup a))(kn:derives G(Le k n))(sc:derives G(scope(a 4)(a 5)n t)):
 derives G(ticket a(scoped n k t)).
Proof. eapply(shifted _ _ _ _ _ _ F kn sc);intros J f m u sg su;rewrite ticket_ren.
 eapply(pack _ _ _ (fun i=>nth i [Zero;u;Zero]Zero));[intros [|[|[|i]]] lt;try lia;
 first[apply zero|exact(field _ _ _ _ _ 2 sg)]|apply and_intro;assumption]. Qed.
Print Assumptions term_ticket.
