(** The physical subject decreases. Five bounded locals include the two
    actual shift outputs, so the induction can consume independently
    collected raw witnesses at any cutoff. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptErasureShift Require Export Resources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition flip(a:env)i:=match i with 0=>a 6|6=>a 0|_=>a i end.
Definition task(a:env)t n y k u v:=Imp(erases(a 0)(a 1)n t y)(Imp(Le k n)
 (Imp(graph(a 6)(a 7)k t u)(Imp(graph(a 6)(a 7)k y v)(erases(a 10)(a 11)(Succ n)u v)))).
Definition schema(_:bool):=task(flip(fun i=>Var(6+i)))(Var 5)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4).
Lemma matrix b a t v:BoundedWalk.instance 5 schema b a t v=task(flip a)t(v 0)(v 1)(v 2)(v 3)(v 4).
Proof. unfold BoundedWalk.instance,schema,task,erases,graph,raw;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. repeat first[apply bounded_imp|apply fact_bounded|constructor]. Qed.
Definition locals n y k u v i:=nth i[n;y;k;u;v]Zero.
Lemma room G a t n y k u v(F:derives G(funded a))(c:derives G(erases(a 0)(a 1)n t y))
 (l:derives G(graph(a 6)(a 7)k t u))(r:derives G(graph(a 6)(a 7)k y v)):
 forall j,j<5->derives G(Le(locals n y k u v j)(a 6)).
Proof.
 assert(larger:derives G(Le(a 0)(a 6)))by(eapply transitive;[apply original_reg,reflexive|exact(reg_room _ _ (base _ _ F))]).
 intros [|[|[|[|[|j]]]]] h;first[exact(transitive _ _ _ _ (field _ _ _ _ _ 0 c)larger)|
 exact(transitive _ _ _ _ (field _ _ _ _ _ 2 c)larger)|exact(field _ _ _ _ _ 0 l)|exact(field _ _ _ _ _ 2 l)|exact(field _ _ _ _ _ 2 r)|lia].
Qed.
Definition smaller G a d:=forall n t y k u v,derives G(Le(Succ t)d)->derives G(Le k n)->
 derives G(erases(a 0)(a 1)n t y)->derives G(graph(a 6)(a 7)k t u)->derives G(graph(a 6)(a 7)k y v)->
 derives G(erases(a 10)(a 11)(Succ n)u v).
Definition past e d:=BoundedWalk.past(BoundedWalk.both 5 schema)e d.
Lemma prior G e d(F:derives G(funded(flip e)))(h:derives G(past e d)):smaller G(flip e)d.
Proof.
 intros n t y k u v lt K C L R.
 pose proof(BoundedWalk.child G 5 schema true e d t(locals n y k u v)h lt(room _ (flip e) _ _ _ _ _ _ F C L R))as S.
 rewrite matrix in S;exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ S C)K)L)R).
Qed.
