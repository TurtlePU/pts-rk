(** Shift the two erasures and the signed equation used by the actual six
    conversion rule. Both classifiers can be open at the insertion cutoff. *)
From Stdlib Require Import List.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptErasureShift Require Induction.
From ManuscriptSignedShift Require ScopedShift Endpoint.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Lemma erasure G a n k t y t' Z (F:derives G(funded a))(K:derives G(Le k n))
 (C:derives G(erases(a 0)(a 1)n t y))(S:derives G(graph(a 6)(a 7)k t t'))
 (use:forall J f,TypingViews.moves G J f->forall y',
 derives J(graph(rn f(a 6))(rn f(a 7))(rn f k)(rn f y)y')->
 derives J(erases(rn f(a 10))(rn f(a 11))(Succ(rn f n))(rn f t')y')->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ScopedShift.shifted G a n k y Z (base _ _ F)K(erased _ _ _ _ _ F C)).
 intros J f m y' g sc;pose proof(m _ F)as frame;rewrite funded_ren in frame.
 pose proof(m _ C)as code;rewrite erases_ren in code.
 pose proof(m _ S)as edge;rewrite graph_ren in edge.
 exact(use _ _ m _ g(ManuscriptErasureShift.Induction.walk J(mapped(rn f)a)_ _ _ _ _ _ frame(m _ K)code edge g)).
Qed.
Lemma signed G a n k e s t x y Z (F:derives G(funded a))(K:derives G(Le k n))
 (E:derives G(ShiftFrame.raw(a 0)(a 1)Tree[n;e;s;t]))(X:derives G(graph(a 6)(a 7)k s x))(Y:derives G(graph(a 6)(a 7)k t y))
 (use:forall J f,TypingViews.moves G J f->forall w,derives J(Le w(bound(rn f e)))->
 derives J(ShiftFrame.raw(rn f(a 10))(rn f(a 11))Tree[Succ(rn f n);w;rn f x;rn f y])->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(result:=Endpoint.shifted G a true n e s t k x y (base _ _ F)K E X Y).
 eapply ex_elim;[exact result|].
 match goal with |-derives (?A::?J) _=>exact(use _ S (ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)
 (and_left _ _ _(here J A))(and_right _ _ _(here J A)))end.
Qed.
