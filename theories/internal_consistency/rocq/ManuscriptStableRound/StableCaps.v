(** Reinstall the cap at a smaller peak using the original query address.
    Every other local register, including both decoded lambda grades, is retained. *)
From Stdlib Require Import List Lia.
From ManuscriptDegreeDescent Require Import DegreeCaps Rehead.
From ManuscriptArithmeticPass Require PassRows.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticStructuralCallBounds
 ArithmeticDiscreteOrder ArithmeticFactTransport ArithmeticOrderDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality.
Definition edit (k:term)(a:env)i:=match i with 1=>k|_=>a i end.
Lemma edited i a k:DegreeCaps.fields i(edit k a)=[subject i a;marks i a;a 0;k].
Proof. destruct i;reflexivity. Qed.
Definition cap_move G V D s h x k t l y p
 (S:derives G(Eq s t))(H:derives G(Eq h l))(X:derives G(Eq x y))(K:derives G(Eq k p))
 (P:derives G(DegreeCaps.cap V D s h x k)):derives G(DegreeCaps.cap V D t l y p).
Proof. eapply(ArithmeticFactTransport.transport _ _ _ _ [s;h;x;k]);[exact(S,(H,(X,(K,tt))))|exact P]. Qed.
Lemma install G V W R D i a k (M:derives G(DegreeCaps.table V W R D))
 (B:forall j,j<DegreeCaps.arity i->derives G(Le(a j)V))
 (row:derives G(DegreeCaps.cap V D(subject i a)(marks i a)(a 0)(a 1)))
 (decrease:derives G(Le k(a 1)))
 (children:CostProgram.facts G V D(DegreeCaps.subtrees i(edit k a)))
 (O:PassRows.outcome_rows G R(Succ W)(DegreeCaps.grades i a))(T:derives G(DegreeCaps.test i a)):
 derives G(DegreeCaps.cap V D(subject i a)(marks i a)(a 0)k).
Proof.
 unfold DegreeCaps.cap;rewrite <-edited;eapply DegreeCaps.install_locals;[exact M| |exact children| | |].
 - intros [|[|j]] lim;try exact(B _ lim);eapply transitive;[exact decrease|apply B,lim].
 - destruct i;apply recover,O.
 - destruct i;exact T.
 - rewrite edited;eapply transitive;[|apply ArithmeticDiscreteOrder.reflects;exact(and_left _ _ _ row)].
   do 4 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|]).
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact decrease|apply reflexive].
Qed.
