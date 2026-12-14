(** Open independent bounded witnesses for the subject, the tagged
    classifier and the labels in one EA context before invoking the IH. *)
From Stdlib Require Import List.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptOperandWalk Require Import WalkCalls.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:= (mapped(rn f)).
Definition predicate:=env->env->env->env->formula.
Definition natural (A:predicate):=forall p a w x f,rename_formula f(A p a w x)=A(act f p)(act f a)(act f w)(act f x).
Definition reader k (A:predicate):=forall G p a w Z,task G p k a w->
 (forall J f,moves G J f->forall x,derives J(A(act f p)(act f a)(act f w)x)->derives J(rename_formula f Z))->derives G Z.
Theorem three k A B C (na:natural A)(nb:natural B)(ra:reader k A)(rb:reader k B)(rc:reader k C)
 (join:forall G p a w x y z,task G p k a w->derives G(A p a w x)->derives G(B p a w y)->derives G(C p a w z)->
 derives G(answer p(coordinates k a)w)):branch k.
Proof.
 intros G p a w src req;pose(t:={|origin:=src;request:=req|}).
 eapply(ra G p a w _ t);intros J f m x hx;rewrite changed_output by exact(licensed src).
 pose(t1:=moved _ _ _ _ _ _ _ m t).
 eapply(rb J _ _ _ _ t1);intros K g n y hy;rewrite changed_output by exact(licensed src).
 pose(t2:=moved _ _ _ _ _ _ _ n t1).
 pose proof(n _ hx)as ax;rewrite na in ax.
 eapply(rc K _ _ _ _ t2);intros L l o z hz;rewrite changed_output by exact(licensed src).
 pose proof(o _ ax)as a1;pose proof(o _ hy)as b1;rewrite na in a1;rewrite nb in b1.
 exact(join _ _ _ _ _ _ _ (moved _ _ _ _ _ _ _ o t2)a1 b1 hz).
Qed.
