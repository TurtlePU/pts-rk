(** Every request addresses an old physical register. For products, the last
    two requests are the stored domain and reabstracted-family lifts. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptErasureShift Require Export Square.
From ManuscriptPassRounds Require Import RoundLogic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition jobs s (x:env) k:=let n:=x 0 in let left:=scoped n k in let right:=scoped(Succ n)(Succ k)in
 match s with
 |epi=>[left(x 3);right(x 4);left(x 9);right(x 10);right(x 11);right(x 12)]
 |elam=>[left(x 1);right(x 2);left(x 3);right(x 4)]
 |eapp=>[left(x 1);left(x 2);left(x 3);left(x 4)]
 |_=>[] end.
Lemma jobs_ren s x k f:map(act(rn f))(jobs s x k)=jobs s(mapped(rn f)x)(rn f k).
Proof. destruct s;reflexivity. Qed.
Definition regs_fit G a s (x:env):=forall i,i<TypingRows.arity(rule s)->derives G(Le(x i)(a 0)).
Theorem offers G a s x k(F:derives G(funded a))(K:derives G(Le k(x 0)))(B:regs_fit G a s x)
 (S:sites G(a 0)(a 3)(Succ(a 2))(a 1)s x):forall j t,nth_error(jobs s x k)j=Some t->derives G(ticket a t).
Proof.
 destruct S as [C O]. destruct s;intros [|[|[|[|[|[|j]]]]]] t h;cbn[jobs nth_error]in h;try discriminate;try(destruct j;discriminate);
 injection h as <-;apply(term_ticket _ _ _ _ _ (base _ _ F)).
 all:try solve[exact K|apply ArithmeticSuccessorDeductions.successor_monotone,K].
 all:first[exact(source _ _ _ _ _ F(C 0 _ _ eq_refl))|exact(source _ _ _ _ _ F(C 1 _ _ eq_refl))|
 exact(erased _ _ _ _ _ F(C 0 _ _ eq_refl))|exact(erased _ _ _ _ _ F(C 1 _ _ eq_refl))|idtac].
 - eapply(lift_scope _ _ _ _ _ F (B 0 ltac:(cbv;lia))(B 11 ltac:(cbv;lia)) (erased _ _ _ _ _ F(C 0 _ _ eq_refl))(O 4 _ _ eq_refl)).
 - exact(lift_scope _ _ _ _ _ F (B 0 ltac:(cbv;lia))(B 12 ltac:(cbv;lia))
    (family_scope _ _ _ _ F(B 0 ltac:(cbv;lia))(B 10 ltac:(cbv;lia))(erased _ _ _ _ _ F(C 1 _ _ eq_refl)))(O 5 _ _ eq_refl)).
Qed.
