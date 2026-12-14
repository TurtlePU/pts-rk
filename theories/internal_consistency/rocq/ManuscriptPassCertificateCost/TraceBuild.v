(** Fund the four trace rules in a single given table. The price for a pair
    is recovered from its two physical child rows before the parent is written. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticCallSyntax ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticPairSquaring ArithmeticTermTowerBounds.
From ManuscriptObservationCost Require Payment.
From ManuscriptPassCertificateCost Require Import Rewrite Double Nested.
From ManuscriptPassCertificateCost Require Writes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation Q:=Double.ceiling. Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition input k a:=nth 2(Rewrite.output k a)Zero.
Definition result k a:=nth 3(Rewrite.output k a)Zero.
Definition children G V H k a:=forall i xs,nth_error(Rewrite.kids k a)i=Some xs->derives G(fact H(Succ V)Code xs).
Lemma price G V H k a d h (tab:derives G(Rewrite.table V H))(rec:children G V H k a)
 (guard:derives G(Rewrite.guards k a))(base:derives G(Le(a 0)(Q d)))(operand:derives G(Le(a 1)(Q d)))
 (source:derives G(Le(input k a)(Q h))): derives G(Le(result k a)(Q(Double.score d h))).
Proof.
 destruct k.
 - eapply transitive;[exact source|apply Double.mono,Double.source].
 - eapply transitive;[exact guard|eapply transitive;[exact base|apply Double.mono,Double.operand]].
 - eapply transitive;[exact operand|apply Double.mono,Double.operand].
 - eapply(Nested.peel G h(a 2)(a 3)_ source);intros J f m t height left right.
   pose proof(m _ tab)as model;rewrite Rewrite.table_ren in model.
   pose proof(m _ (rec 0 _ eq_refl))as L;pose proof(m _ (rec 1 _ eq_refl))as R;rewrite fact_rename in L,R.
   pose(cap:=transitive _ _ _ _ (m _ base)(Double.bump 1 J(rn f d))).
   pose(sl:=Nested.square J _ _ _(m _ operand)(m _ (and_left _ _ _ guard))).
   pose(sr:=Nested.square J _ _ _(m _ operand)(m _ (and_right _ _ _ guard))).
   pose(l:=Nested.accepted J _ _ (rn f(a 0))(rn f(a 6))(rn f(a 2))(rn f(a 4))(Succ(rn f d))t model L cap sl left).
   pose(r:=Nested.accepted J _ _ (rn f(a 0))(rn f(a 7))(rn f(a 3))(rn f(a 5))(Succ(rn f d))t model R cap sr right).
   change(derives J(Le(rn f(pair_term(a 4)(a 5)))(Q(Double.score(rn f d)(rn f h))))).
   rewrite ArithmeticCallSyntax.pair_rename;eapply right_equality;[|exact(Double.join _ _ _ _ l r)].
   unfold Double.ceiling;do 2 apply exponential;apply symmetry;eapply transitivity;
   [unfold Double.score;apply addition_right,multiplication_right;exact height|apply Double.step].
Qed.
Lemma address G W A B C D (a:derives G(Le A(it 32 W)))(b:derives G(Le B(it 32 W)))
 (c:derives G(Le C(it 32 W)))(d:derives G(Le D(it 32 W))):derives G(Le(invoke Code[A;B;C;D])(it 256 W)).
Proof.
 pose(env:=fun i=>nth i[A;B;C;D]Zero).
 pose proof(Writes.fits G W(invoke Code[Var 0;Var 1;Var 2;Var 3])4 env ltac:(vm_compute;lia)
   ltac:(intros [|[|[|[|i]]]] n;try lia;first[exact a|exact b|exact c|exact d]))as fit.
 rewrite ArithmeticCallSyntax.invoke_subst in fit;exact fit.
Qed.
Theorem write G W V H k a d h (tab:derives G(Rewrite.table V H))(room:derives G(Le(it 256 W)V))
 (limit:derives G(Le(Q(Double.score d h))(it 32 W)))(rec:children G V H k a)(guard:derives G(Rewrite.guards k a))
 (base:derives G(Le(a 0)(Q d)))(operand:derives G(Le(a 1)(Q d)))(source:derives G(Le(input k a)(Q h))):
 derives G(And(fact H(Succ V)Code(Rewrite.output k a))(Le(result k a)(Q(Double.score d h)))).
Proof.
 pose(cost:=price G V H k a d h tab rec guard base operand source).
 pose(dc:=transitive _ _ _ _ (Double.mono _ _ _ (Double.operand G d h))limit).
 pose(hc:=transitive _ _ _ _ (Double.mono _ _ _ (Double.source G d h))limit).
 pose(A:=transitive _ _ _ _ base dc);pose(B:=transitive _ _ _ _ operand dc).
 pose(C:=transitive _ _ _ _ source hc);pose(D:=transitive _ _ _ _ cost limit).
 pose(adr:=transitive _ _ _ _ (address G W _ _ _ _ A B C D)room).
 pose(top:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 32 256 ltac:(lia) G W)room).
 apply and_intro;[|exact cost]. apply Rewrite.install;[exact tab| |exact rec|exact guard|destruct k;exact adr].
 pose(A':=transitive _ _ _ _ A top);pose(B':=transitive _ _ _ _ B top).
 pose(C':=transitive _ _ _ _ C top);pose(D':=transitive _ _ _ _ D top).
 destruct k;intros i bounds;cbn [arity] in bounds;
 destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;try first[exact A'|exact B'|exact C'|exact D'].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact C'].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact C'].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact D'].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact D'].
 - exact(Payment.within _ _ _ _ _ 1(rec 0 _ eq_refl)).
 - exact(Payment.within _ _ _ _ _ 1(rec 1 _ eq_refl)).
Qed.
Print Assumptions write.
