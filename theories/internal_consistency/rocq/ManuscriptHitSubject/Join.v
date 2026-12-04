(** With the annotation and body read from the processed lambda's Code
    clause, construct the input application Code and compose its two signed
    child paths with the actual erased contraction. *)
From ManuscriptHitSubject Require Window.
From ManuscriptHitFamilies Require Cuts Edges Receive Rows.
From ManuscriptUntaggedEquality Require StagePrices.
From ManuscriptSourceSix Require Import ChurchCongruence.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptFixedSubstitute Require Prices.
From ManuscriptErasureSubstitute Require Import RawWrites Answer AnswerViews.
From ManuscriptPassJoins Require PassErasure.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn := rename_term.
Local Abbreviation ap := (binary TApp).
Local Abbreviation lam := (binary TLam).
Local Abbreviation dummy := TypingProgram.dummy.

Lemma signed_ren V H n p l r f : rename_formula f(SignedRows.row V H n p l r)=
 SignedRows.row(rn f V)(rn f H)(rn f n)(rn f p)(rn f l)(rn f r).
Proof. unfold SignedRows.row;rewrite fact_rename;reflexivity. Qed.
Local Opaque ArithmeticTermTowerBounds.iterate.
Section Local.
Variables (G:list formula)(z V H W R P:term)(K:nat->term)(world:Window.frame G z V H W R P K).
Let U:=Window.raw_width z.
Let X:=Window.width z.
Let S:=it 512 z.
Let A:=it 2048 z.
Let at_six:=Window.member _ _ _ _ _ _ _ _ world.
Let orig:=Window.raw_model _ _ _ _ _ _ _ _ world.
Let v:=Window.six_bound world.
Let w:=Window.raw_bound world.
Let old:=Window.source world.
Let joint:=Window.joint world.
Local Lemma assembled n f u x l r v0 a b ev eb y ef eu
 (operator:derives G(erases V H n f l))(operand:derives G(erases V H n u r))
 (fn:derives G(erases V H n(lam a b)(lam dummy eb)))(arg:derives G(erases V H n v0 ev))
 (op_edge:derives G(SignedRows.row V H n ef l(lam dummy eb)))
 (arg_edge:derives G(SignedRows.row V H n eu r ev))
 (cut:derives G(sub U P Zero ev eb y))(out:derives G(erases X(K 2)n x y)):
 derives G(Rows.result X X(K 2)n(ap f u)x).
Proof.
 assert(uw:derives G(Le S U))by(apply ArithmeticTermTowerBounds.height_monotone;lia).
 pose(scope:=Edges.scoped G z V H W R U P v w old joint orig uw).
 pose(paths:=Edges.path G z V H W R U P S(K 0)v w old joint orig (at_six 0 ltac:(lia))uw(reflexive _ _)).
 eapply(Receive.package _ _ _ _ _ _ (ap l r) y (Window.application _ _ _ _ _ _ _ _ world _ _ _ _ _ operator operand) out).
 eapply(PassErasure.fire G S(K 0)A(K 1)X(K 2)U P n S S l r eb ev y
  (at_six 0 ltac:(lia))(at_six 1 ltac:(lia))(at_six 2 ltac:(lia))orig).
 - exact(StagePrices.paid G false StagePrices.variable 512 2112 z ltac:(vm_compute;lia)).
 - exact(StagePrices.paid G true StagePrices.variable 512 2048 z ltac:(vm_compute;lia)).
 - apply ArithmeticTermTowerBounds.height_monotone;lia.
 - apply Window.fee.
 - exact(scope _ _ _ operand).
 - exact(scope _ _ _ fn).
 - exact(scope _ _ _ arg).
 - exact cut.
 - exact(paths _ _ _ _ operator(Edges.written _ _ _ _ _ _ ef op_edge)).
 - exact(paths _ _ _ _ operand(Edges.written _ _ _ _ _ _ eu arg_edge)).
Qed.
End Local.
Ltac normalized h :=
 rewrite ?Rows.result_ren,?erases_ren,?signed_ren,?sub_ren in h;
 unfold Window.width,Window.raw_width in h; rewrite ?ArithmeticTermTowerBounds.iterate_rename in h;
 cbn [rename_term] in h; rewrite ?ArithmeticBinaryConstructors.binary_rename in h.
Ltac carried m h := let row:=fresh "row" in pose proof(m _ h)as row;normalized row;exact row.
Ltac target :=
 rewrite Rows.result_ren;unfold Window.width;rewrite !ArithmeticTermTowerBounds.iterate_rename;
 rewrite ?ArithmeticBinaryConstructors.binary_rename.

Theorem from_body G z V H W R P K (world:Window.frame G z V H W R P K) n f u x l r v0 a b ev eb ef eu
 (operator:derives G(erases V H n f l))(operand:derives G(erases V H n u r))
 (fn:derives G(erases V H n(lam a b)(lam dummy eb)))(arg:derives G(erases V H n v0 ev))
 (body:derives G(erases V H(Succ n)b eb))
 (op_edge:derives G(SignedRows.row V H n ef l(lam dummy eb)))
 (arg_edge:derives G(SignedRows.row V H n eu r ev))
 (cut:derives G(sub W R Zero v0 b x)):
 derives G(Rows.result(Window.width z)(Window.width z)(K 2)n(ap f u)x).
Proof.
 pose(out:=Window.member _ _ _ _ _ _ _ _ world 2 ltac:(lia)).
 pose(orig:=Window.raw_model _ _ _ _ _ _ _ _ world).
 pose(side:=and_intro _ _ _ arg(and_intro _ _ _ body cut)).
 assert(room:derives G(Le(it Prices.six z)(Window.width z)))by(apply ArithmeticTermTowerBounds.height_monotone;unfold Prices.six;lia).
 pose(t:=Cuts.into G z V H W R (Window.raw_width z)P (Window.width z)(K 2) n v0 b x ev eb
  (Window.six_bound world)(Window.raw_bound world)(Window.source world)(Window.joint world)orig out(reflexive _ _)room side).
 eapply Answer.read;[exact t|];intros J j y m actual code;target.
 eapply(assembled _ _ _ _ _ _ _ _ (Window.move _ _ _ _ _ _ _ _ _ _ m world)
  (rn j n)(rn j f)(rn j u)(rn j x)(rn j l)(rn j r)(rn j v0)(rn j a)(rn j b)(rn j ev)(rn j eb)y(rn j ef)(rn j eu)).
 - carried m operator.
 - carried m operand.
 - carried m fn.
 - carried m arg.
 - carried m op_edge.
 - carried m arg_edge.
 - normalized actual;exact actual.
 - normalized code;exact code.
Qed.
Print Assumptions from_body.
