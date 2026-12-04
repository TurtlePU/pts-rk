(** Exact measured child rows at lambda, application and list nodes. The
    application and lambda witness encodings can both be pairs; the domain
    formation tag resolves that overlap. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticCallCongruence.
From ObserverExpansion Require Export WalkMass.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition marker:=atom CAbstraction.
Lemma impossible_domain G U K p (M:derives G(CostProgram.model U K))(P:derives G(ask K U(fm false marker p))):derives G Bot.
Proof. eapply(inspect _ U Zero Zero K false true false [marker;p] Bot M P);intros i inc J f move F C;destruct i;cbn [group In] in inc;try solve[exfalso;intuition discriminate].
 - eapply imp_elim;[apply(ArithmeticCallBounds.numeral_distinct (tag_number GEmpty)(tag_number CAbstraction));discriminate|exact(F 0)].
 - exact(ArithmeticTreeDeductions.pair_small J(Var 0)(Var 1)(tag_number CAbstraction)(tag_bound _) (F 0)).
Qed.
Lemma change_q G U K b q q' p (Q:derives G(Eq q q'))(P:derives G(ask K U(fm b q p))):derives G(ask K U(fm b q' p)).
Proof. apply(ArithmeticFactTransport.transport _ _ _ _ [q;p] [q';p] (Q,(eq_reflexivity _ _,tt)) P). Qed.
Lemma change_w G U K b q q' d d' p p' h (Q:derives G(Eq q q'))(D:derives G(Eq d d'))(P:derives G(Eq p p'))
 (C:derives G(ask K U(wt b q d p h))):derives G(ask K U(wt b q' d' p' h)).
Proof. apply(ArithmeticFactTransport.transport _ _ _ _ [q;d;p;h] [q';d';p';h] (Q,(D,(P,(eq_reflexivity _ _,tt)))) C). Qed.
Local Ltac allowed inc:=cbn [group In] in inc;try solve[exfalso;intuition discriminate].
Local Ltac atom_pair J f a b tag F:=exact(ArithmeticTreeDeductions.pair_small J a b(tag_number tag)(tag_bound _)(ArithmeticEquality.symmetry _ _ _ F)).
Local Abbreviation first:=ArithmeticPairDeductions.first.
Local Abbreviation second:=ArithmeticPairDeductions.second.
Lemma lambda_row G U K x q d p k Z (M:derives G(CostProgram.model U K))
 (P:derives G(ask K U(wt true(pair_term x q)(unary CAbstraction d)p k)))
 (use:forall J f u v h,mv G J f->derives J(ask(rn f K)(rn f U)(fm false(rn f x)u))->
 derives J(ask(rn f K)(rn f U)(wt true(rn f q)(rn f d)v h))->
 derives J(Eq(mass_arrow u v)(rn f p))->derives J(Eq(Add(mass_arrow u v)h)(rn f k))->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply(inspect G U Zero Zero K false false true [pair_term x q;unary CAbstraction d;p;k] Z M P).
 intros i inc J f move F C;destruct i;allowed inc.
 - apply false_elim;atom_pair J f marker (rn f d) CSort (F 1).
 - apply false_elim;atom_pair J f marker (rn f d) CVar (F 1).
 - apply(use J f (Var 3)(Var 4)(Var 5) move);try exact(F 2);try exact(F 3).
   + apply(change_q _ _ _ false _ _ _ (first _ _ _ _ _ (F 0))(C 0 _ _ eq_refl)).
   + exact(change_w _ _ _ true _ _ _ _ _ _ _ (second _ _ _ _ _(F 0))(second _ _ _ _ _(F 1))(eq_reflexivity _ _)(C 1 _ _ eq_refl)).
 - apply false_elim;pose proof(move _ M) as N;rewrite model_ren in N.
   pose proof(WalkMass.project _ _ _ false _ _ _ _ N (C 2 _ _ eq_refl)) as B.
   eapply impossible_domain;[exact N|eapply change_q;[exact(first _ _ _ _ _(F 1))|exact B]].
Qed.
Lemma app_row G U K x q d s p k Z (M:derives G(CostProgram.model U K))
 (guard:derives G(Not(Eq marker x)))
 (P:derives G(ask K U(wt true q (pair_term x(pair_term d s))p k)))
 (use:forall J f u v h j,mv G J f->derives J(ask(rn f K)(rn f U)(fm true(rn f q)v))->
 derives J(ask(rn f K)(rn f U)(wt true(pair_term(rn f x)(rn f q))(rn f d)(mass_arrow u v)h))->
 derives J(ask(rn f K)(rn f U)(wt false(rn f x)(rn f s)u j))->
 derives J(Eq v(rn f p))->derives J(Eq(cost_app v h j)(rn f k))->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply(inspect G U Zero Zero K false false true [q;pair_term x(pair_term d s);p;k] Z M P).
 intros i inc J f move F C;destruct i;allowed inc.
 - apply false_elim;atom_pair J f (rn f x) (pair_term(rn f d)(rn f s)) CSort (F 1).
 - apply false_elim;atom_pair J f (rn f x) (pair_term(rn f d)(rn f s)) CVar (F 1).
 - apply false_elim;eapply imp_elim;[exact(move _ guard)|exact(first _ _ _ _ _(F 1))].
 - apply(use J f (Var 5)(Var 4)(Var 6)(Var 7) move);try exact(F 2);try exact(F 3).
   + exact(change_q _ _ _ true _ _ _ (F 0)(C 0 _ _ eq_refl)).
   + eapply change_w;[apply ArithmeticCallCongruence.pair_equal;[exact(first _ _ _ _ _(F 1))|exact(F 0)]|
     exact(first _ _ _ _ _(second _ _ _ _ _(F 1)))|apply eq_reflexivity|exact(C 1 _ _ eq_refl)].
   + eapply change_w;[exact(first _ _ _ _ _(F 1))|exact(second _ _ _ _ _(second _ _ _ _ _(F 1)))|apply eq_reflexivity|exact(C 2 _ _ eq_refl)].
Qed.
Lemma cons_row G U K q x d s p k Z (M:derives G(CostProgram.model U K))
 (P:derives G(ask K U(wt false(pair_term q x)(pair_term d s)p k)))
 (use:forall J f v u h j,mv G J f->derives J(ask(rn f K)(rn f U)(wt true(rn f q)(rn f d)v h))->
 derives J(ask(rn f K)(rn f U)(wt false(rn f x)(rn f s)u j))->derives J(Eq(Add v u)(rn f p))->
 derives J(Eq(Add h j)(rn f k))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(inspect G U Zero Zero K false false false [pair_term q x;pair_term d s;p;k] Z M P).
 intros i inc J f move F C;destruct i;cbn [group In] in inc;try solve[exfalso;intuition discriminate].
 - apply false_elim;atom_pair J f (rn f q) (rn f x) GEmpty (F 0).
 - apply(use J f (Var 4)(Var 5)(Var 6)(Var 7) move);try exact(F 2);try exact(F 3).
   + exact(change_w _ _ _ true _ _ _ _ _ _ _ (first _ _ _ _ _(F 0))(first _ _ _ _ _(F 1))(eq_reflexivity _ _)(C 0 _ _ eq_refl)).
   + exact(change_w _ _ _ false _ _ _ _ _ _ _ (second _ _ _ _ _(F 0))(second _ _ _ _ _(F 1))(eq_reflexivity _ _)(C 1 _ _ eq_refl)).
Qed.
