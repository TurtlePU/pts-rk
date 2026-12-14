(** Choose the proof at the actual shortened telescope and cutoff. Its raw,
    six and label tables remain those of the incoming deletion request. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Import Invariant Services.
From ManuscriptDeletionWalk Require Child.
From ManuscriptPassCertificateCost Require Double Nested Rewrite.
From ManuscriptPricedDeletion Require SmallTable Leaves Pick.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition paired(p x w:env)q:=CertificateLabels.paired(p 16)(p 17)(p 14)(p 15)(w 1)(w 3)(w 4)q(w 11)(w 12)(w 13)(x 6).
Definition selected(p x w:env)B F X S:=Invariant.answer(SmallTable.params p B Zero Zero Zero F X S)x w.
Definition product k G(p w:env) bound z:Type:=match k with
 | Leaves.product_leaf => (derives G(ErasureFunctionViews.erases(p 14)(p 15)(w 1)(w 5)z)*le G(w 1)bound*
   le G(w 11)bound*le G(it 512 bound)(p 12))%type
 | _=>unit end.
Theorem at_request G p x w k tail B F X S d h bound z
 (fixed0:derives G(fixed p))(old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (typing:derives G(TypingInduction.judgment p x))(req:derives G(request p x w))(zero:derives G(Eq(w 0)Zero))
 (visible:forall i,i<14->i<>9->le G(w i)(p 25))(shape:derives G(Eq(x 0)(unary(Leaves.tag k)tail)))
 (fields:product k G p w bound z)(s:le G(w 11)B)(l:le G(w 12)B)(t:le G(w 13)B)(small:le G F(p 21))
 (budget:SmallTable.budget G F X S B(w 9)(x 0)d h):derives G(selected p x w B F X S).
Proof.
 pose(p':=SmallTable.params p B tail bound z F X S). pose(v:=SmallTable.clocks w d h).
 pose(env:=SmallTable.fixed_at G p B tail bound z F X S (w 9)(x 0)d h fixed0 small budget).
 destruct budget as [table fee lim base arg body].
 assert(need:derives G(inputs p' x v)).
 { apply and_intro;[apply and_intro;[|exact(and_right _ _ _ req)]|].
   - exact(and_intro _ _ _ (and_left _ _ _(and_left _ _ _ req))(and_intro _ _ _ s(and_intro _ _ _ l t))).
   - exact(and_intro _ _ _ base(and_intro _ _ _ arg(and_intro _ _ _ body lim))). }
 assert(guarded:derives G(Leaves.guard k p' x v)).
 { destruct k;[exact shape|exact shape|]. destruct fields as [[[code depth]full]donor].
   exact(and_intro _ _ _ shape(and_intro _ _ _ code(and_intro _ _ _ depth(and_intro _ _ _ full donor)))). }
 pose(stored:=transitive _ _ _ _ lim(receiver _ p' 11 _ eq_refl env)).
 pose(bill:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 2 G(Double.score d h))stored).
 assert(fits:forall i,i<16->le G(v i)(p' 25)).
 { intros i hi;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]];try lia;
   first[solve[apply visible;lia]|exact(transitive _ _ _ _ arg(transitive _ _ _ _ (Double.mono _ _ _(Double.operand G d h))stored))|
    exact(transitive _ _ _ _ (Double.operand G d h)bill)|exact(transitive _ _ _ _ (Double.source G d h)bill)]. }
 exact(Leaves.run k G p' x v env old typing zero fits guarded need).
Qed.
Lemma selected_ren p x w B F X S f:rename_formula f(selected p x w B F X S)=
 selected(act f p)(act f x)(act f w)(rn f B)(rn f F)(rn f X)(rn f S).
Proof. unfold selected;rewrite answer_ren;reflexivity. Qed.
Theorem read G p x w B F X S d h Z
 (budget:SmallTable.budget G F X S B(w 9)(x 0)d h)(written:derives G(selected p x w B F X S))
 (use:forall J f,TypingViews.moves G J f->forall q,derives J(paired(act f p)(act f x)(act f w)q)->
  derives J(Rewrite.row(rn f X)(rn f S)(rn f B)(rn f(w 9))(rn f(x 0))q)->
  le J q(Q(Double.score(rn f d)(rn f h)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Child.open_answer _ _ _ _ _ written);intros J f m q r.
 destruct(Pick.move _ _ _ _ _ _ _ _ _ _ _ m budget)as [tab fee lim raw arg body].
 pose(trace:=and_right _ _ _ r);apply(use J f m q(and_left _ _ _ r)trace).
 exact(Nested.accepted _ _ _ _ _ _ _ _ _ tab trace raw arg body).
Qed.
Print Assumptions at_request.
Print Assumptions read.
