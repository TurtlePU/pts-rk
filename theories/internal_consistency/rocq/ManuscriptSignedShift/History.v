(** A bounded EA induction on the original certificate, quantifying the
    cutoff together with the depth and both endpoints at every child. *)
From Stdlib Require Import Arith.PeanoNat List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorEquality.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptSignedShift Require Export Requests.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation env:=RoundLogic.env.
Definition input (a:env)b n d s t:=raw(a 0)(a 1)(op(kind_of b))[n;d;s;t].
Definition result a b n d s t k:=ticket a(Job(kind_of b)n d s t k).
Definition task a b n d s t k:=Imp(input a b n d s t)(Imp(Le k n)(result a b n d s t k)).
Definition schema b:=task(fun i=>Var(5+i))b(Var 0)(Var 4)(Var 1)(Var 2)(Var 3).
Lemma matrix a b d v:BoundedWalk.instance 4 schema b a d v=task a b(v 0)d(v 1)(v 2)(v 3).
Proof. unfold BoundedWalk.instance,schema,task,input,raw,result;cbn[subst_formula];rewrite fact_subst,ticket_sub;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply Tickets.small]]. Qed.
Definition past:=BoundedWalk.past(BoundedWalk.both 4 schema).
Definition xs n s t k i:=nth i[n;s;t;k]Zero.
Lemma room G a b n d s t k (K:derives G(Le k n))(D:derives G(input a b n d s t)):
 forall j,j<4->derives G(Le(xs n s t k j)(a 0)).
Proof. intros [|[|[|[|j]]]] lt;first[exact(field _ _ _ _ _ 0 D)|exact(field _ _ _ _ _ 2 D)|
 exact(field _ _ _ _ _ 3 D)|exact(transitive _ _ _ _ K(field _ _ _ _ _ 0 D))|lia]. Qed.
Lemma prior G a root (I:derives G(past a root)):smaller G a root.
Proof. intros b n d s t k lt K D;pose proof(BoundedWalk.child G 4 schema b a root d(xs n s t k)I lt(room _ _ _ _ _ _ _ _ K D))as child.
 rewrite matrix in child;exact(imp_elim _ _ _ (imp_elim _ _ _ child D) K). Qed.
Definition templ b:=result(fun i=>Var(5+i))b(Var 0)(Var 1)(Var 2)(Var 3)(Var 4).
Lemma at_value a b u:ArithmeticFusedSymbolicVectorClock.value 5(templ b)a u=result a b(u 0)(u 1)(u 2)(u 3)(u 4).
Proof. unfold ArithmeticFusedSymbolicVectorClock.value,templ,result;rewrite ticket_sub.
 unfold ticket,RoundLogic.locals;f_equal;apply RoundLogic.call_ext;intro i;unfold RoundLogic.mapped;
 cbn [subst_term];unfold ArithmeticFusedSymbolicVectorClock.assignment;
 rewrite (proj2(Nat.ltb_ge (5+i)5) ltac:(lia));replace(5+i-5) with i by lia;reflexivity. Qed.
Lemma align G a b u v (E:forall i,i<5->derives G(Eq(u i)(v i)))(D:derives G(result a b(u 0)(u 1)(u 2)(u 3)(u 4))):
 derives G(result a b(v 0)(v 1)(v 2)(v 3)(v 4)).
Proof. rewrite <-at_value;eapply ArithmeticFusedSymbolicVectorEquality.transport;[exact E|rewrite at_value;exact D]. Qed.
Print Assumptions prior.
