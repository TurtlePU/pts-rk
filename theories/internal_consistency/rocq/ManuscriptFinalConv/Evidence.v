(** The endpoint requested from tagged source equality. The three physical
    witnesses live in one six table. Only the equation key is charged to
    the earlier typing digit. *)
From Stdlib Require Import List Lia.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition rows V H z n A B x y ep:=And(fact H(Succ V)Code[n;A;x])
 (And(fact H(Succ V)Code[n;B;y])(And(fact H(Succ V)Tree[n;ep;x;y])(Le ep z))).
Definition template:=rows(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 8)(Var 0)(Var 1)(Var 2).
Definition packet V H z n A B:=RoundLogic.locals 3 V template[V;H;z;n;A;B](fun _=>Zero).
Lemma small V H z n A B:bounded(packet V H z n A B).
Proof. apply RoundLogic.locals_bounded;unfold template,rows;repeat first[apply bounded_and|apply fact_bounded|constructor]. Qed.
Lemma moved V H z n A B f:rename_formula f(packet V H z n A B)=packet(rn f V)(rn f H)(rn f z)(rn f n)(rn f A)(rn f B).
Proof. unfold packet;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma applied V H z n A B s:subst_formula s(packet V H z n A B)=packet(subst_term s V)(subst_term s H)(subst_term s z)(subst_term s n)(subst_term s A)(subst_term s B).
Proof. unfold packet;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma layout V H z n A B a:RoundLogic.call template(RoundLogic.front 3 a++[V;H;z;n;A;B])(fun _=>Zero)=
 rows V H z n A B(a 0)(a 1)(a 2).
Proof. unfold RoundLogic.call,template,rows;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma put G V H z n A B x y ep (l:derives G(fact H(Succ V)Code[n;A;x]))
 (r:derives G(fact H(Succ V)Code[n;B;y]))(signed:derives G(fact H(Succ V)Tree[n;ep;x;y]))
 (paid:derives G(Le ep z)):derives G(packet V H z n A B).
Proof.
 pose(a:=fun i=>nth i[x;y;ep]Zero).
 eapply(RoundLogic.introduce G 3 V template _ _ a).
 - intros [|[|[|i]]] inside;try lia;first[exact(Payment.within _ _ _ _ _ 2 l)|
   exact(Payment.within _ _ _ _ _ 2 r)|exact(Payment.within _ _ _ _ _ 1 signed)].
 - rewrite layout;exact(and_intro _ _ _ l(and_intro _ _ _ r(and_intro _ _ _ signed paid))).
Qed.
Theorem read G V H z n A B Z (has:derives G(packet V H z n A B))
 (use:forall J f,mv G J f->forall x y ep,derives J(rows(rn f V)(rn f H)(rn f z)(rn f n)(rn f A)(rn f B)x y ep)->
   derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 3 _ _ _ _ _ has);intros J f m v fits data;cbn[map]in data;rewrite layout in data;exact(use _ _ m _ _ _ data). Qed.
Print Assumptions read.
Print Assumptions put.
