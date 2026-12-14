(** All three conversion premises at a common receiver. The existential
    block bounds the written signed equality by the original equality squared. *)
From Stdlib Require Import List Lia.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptOperandWeakening Require ConversionRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition facts b V H n A B e x y w:=And(Le x b)(And(Le y b)(And(Le w(bound e))(And(erases V H(Succ n)A x)
 (And(erases V H(Succ n)B y)(fact H(Succ V)Tree[Succ n;w;x;y]))))).
Definition matrix:=facts(Var 9)(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 8)(Var 0)(Var 1)(Var 2).
Definition packet b V H n A B e:=locals 3 V matrix[V;H;n;A;B;e;b](fun _=>Zero).
Lemma exact_fields b V H n A B e x y w:RoundLogic.call matrix[x;y;w;V;H;n;A;B;e;b](fun _=>Zero)=facts b V H n A B e x y w.
Proof. unfold RoundLogic.call,matrix,facts,erases;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma packet_ren b V H n A B e f:rename_formula f(packet b V H n A B e)=packet(rn f b)(rn f V)(rn f H)(rn f n)(rn f A)(rn f B)(rn f e).
Proof. unfold packet;rewrite locals_ren;reflexivity. Qed.
Lemma put G b V H n A B e x y w (P:derives G(facts b V H n A B e x y w)):derives G(packet b V H n A B e).
Proof. pose(eq0:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ P))))).
 eapply(RoundLogic.introduce G 3 V matrix _ _ (fun k=>nth k[x;y;w]Zero)).
 - intros [|[|[|j]]]small;try lia;first[exact(ShiftFrame.field _ _ _ _ _ 2 eq0)|exact(ShiftFrame.field _ _ _ _ _ 3 eq0)|exact(ShiftFrame.field _ _ _ _ _ 1 eq0)].
 - change(derives G(RoundLogic.call matrix[x;y;w;V;H;n;A;B;e;b](fun _=>Zero)));rewrite exact_fields;exact P.
Qed.
Lemma open_packet G b V H n A B e Z (P:derives G(packet b V H n A B e))
 (use:forall J f,TypingViews.moves G J f->forall x y w,derives J(facts(rn f b)(rn f V)(rn f H)(rn f n)(rn f A)(rn f B)(rn f e)x y w)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 3 _ _ _ _ _ P);intros J f m t fits d;cbn[front seq map List.app]in d;rewrite exact_fields in d;exact(use _ _ m _ _ _ d). Qed.
Lemma both G a n k e s t A B x y(F:derives G(funded a))(K:derives G(Le k n))
 (E:derives G(ShiftFrame.raw(a 0)(a 1)Tree[n;e;s;t]))
 (X:derives G(graph(a 6)(a 7)k s x))(L:derives G(erases(a 10)(a 11)(Succ n)A x))
 (Y:derives G(graph(a 6)(a 7)k t y))(R:derives G(erases(a 10)(a 11)(Succ n)B y)):
 derives G(packet(a 6)(a 10)(a 11)n A B e).
Proof. eapply(ConversionRows.signed _ a _ _ _ _ _ _ _ _ F K E X Y);intros J f m w small row;rewrite packet_ren.
 pose proof(m _ L)as l;pose proof(m _ R)as r;rewrite erases_ren in l,r.
 pose(bx:=m _ (ShiftFrame.field _ _ _ _ _ 2 X));pose(by0:=m _ (ShiftFrame.field _ _ _ _ _ 2 Y)).
 apply(put _ _ _ _ _ _ _ _ (rn f x)(rn f y)w);unfold facts;
 apply and_intro;[exact bx|apply and_intro;[exact by0|apply and_intro;[exact small|apply and_intro;[exact l|apply and_intro;assumption]]]].
Qed.
Lemma left_ready G a n k e s t A B b x(F:derives G(funded a))(K:derives G(Le k n))
 (E:derives G(ShiftFrame.raw(a 0)(a 1)Tree[n;e;s;t]))
 (X:derives G(graph(a 6)(a 7)k s x))(L:derives G(erases(a 10)(a 11)(Succ n)A x))
 (right:derives G(erases(a 0)(a 1)n b t))(rb:derives G(graph(a 6)(a 7)k b B)):
 derives G(packet(a 6)(a 10)(a 11)n A B e).
Proof.
 eapply(ConversionRows.erasure _ a _ _ _ _ _ _ F K right rb);intros J f m y Y R;rewrite packet_ren.
 pose proof(m _ F)as frame;rewrite funded_ren in frame.
 pose proof(m _ E)as eq0;unfold ShiftFrame.raw in eq0;rewrite fact_rename in eq0.
 pose proof(m _ X)as g;rewrite graph_ren in g;pose proof(m _ L)as l;rewrite erases_ren in l.
 exact(both J(mapped(rn f)a)_ _ _ _ _ _ _ _ _ frame(m _ K)eq0 g l Y R).
Qed.
Theorem construct G a n k A B A' B' s t e(F:derives G(funded a))(K:derives G(Le k n))
 (left:derives G(erases(a 0)(a 1)n A s))(right:derives G(erases(a 0)(a 1)n B t))
 (E:derives G(ShiftFrame.raw(a 0)(a 1)Tree[n;e;s;t]))
 (la:derives G(graph(a 6)(a 7)k A A'))(rb:derives G(graph(a 6)(a 7)k B B')):
 derives G(packet(a 6)(a 10)(a 11)n A' B' e).
Proof.
 eapply(ConversionRows.erasure _ a _ _ _ _ _ _ F K left la);intros J f m x X L;rewrite packet_ren.
 pose proof(m _ F)as frame;rewrite funded_ren in frame.
 pose proof(m _ E)as eq0;unfold ShiftFrame.raw in eq0;rewrite fact_rename in eq0.
 pose proof(m _ right)as r;rewrite erases_ren in r;pose proof(m _ rb)as g;rewrite graph_ren in g.
 exact(left_ready J(mapped(rn f)a)_ _ _ _ _ _ _ _ _ frame(m _ K)eq0 X L r g).
Qed.
Print Assumptions construct.
