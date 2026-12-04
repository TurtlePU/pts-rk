(** Rebuild measured nodes at the identical Walk output fields using one table. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkCostJoin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation left_le:=ArithmeticAdditionCancellation.extend_right.
Local Abbreviation right_le:=ArithmeticDigitBounds.extend_left.
Local Ltac move_fn move H:=let P:=fresh in pose proof(move _ H) as P;rewrite fn_ren in P;exact P.
Local Ltac move_cost move D:=let P:=fresh in pose proof(move _ D) as P;rewrite cost_ren in P;exact P.
Lemma var_cost G V K q d p k xs ds m j
 (M:derives G(assume V K))(Q:raw_fit G V q)(E:raw_fit G V(atom CVar))
 (Y:raw_fit G V(pair_term q xs))(S:raw_fit G V(pair_term d ds))
 (D:derives G(cost(width V) K true q d p k))(B:derives G(cost(width V) K false xs ds m j)):
 derives G(out(width V) K true q(atom CVar)(pair_term q xs)(pair_term d ds)p k m j).
Proof.
 pose proof(WalkMass.project _ _ _ true _ _ _ _ M D) as F.
 pose proof(and_left _ _ _(and_right _ _ _(weight_bounds _ _ _ true _ _ _ _ M D))) as pk.
 eapply pack with (h:=p)(l:=Add p m)(v:=Add k j).
 - exact(put _ _ _ true q(atom CVar)p p var_leaf (regs[q;p]) eq_refl Q E M (F,tt)).
 - exact(put _ _ _ false(pair_term q xs)(pair_term d ds)(Add p m)(Add k j) more_args(regs[q;xs;d;ds;p;m;k;j]) eq_refl Y S M (D,(B,tt))).
 - exact pk.
 - eapply left_equality;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticAdditionOrder.right_monotone,pk].
 - eapply right_equality;[apply ArithmeticAdditionOrder.commutative|apply reflexive].
Qed.
Lemma lambda_paid G V K x q d e u p h xs ds ys es m j
 (M:derives G(assume V K))(Q:raw_fit G V(pair_term x q))(E:raw_fit G V(unary CAbstraction e))
 (H:derives G(fn(width V)K true q d xs ds ys es e))(X:derives G(ask K(width V)(fm false x u)))
 (R:derives G(cost(width V)K true q d p h))(B:derives G(cost(width V) K false xs ds m j)):
 derives G(out(width V) K true(pair_term x q)(unary CAbstraction e)ys es(mass_arrow u p)(Add(mass_arrow u p)h)m j).
Proof.
 pose proof(receive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H R B) as O;
 eapply(open_out _ _ _ _ _ _ _ _ _ _ _ _ _ O);intros J f v l t move C N hv ml tj;rewrite out_ren.
 pose(P:=mass_arrow(rn f u)(rn f p)).
 eapply pack with (h:=Add P v)(l:=l)(v:=t).
 - exact(put J (rn f V)(rn f K) true(pair_term(rn f x)(rn f q))(unary CAbstraction(rn f e))
   P (Add P v) lambda (regs[rn f x;rn f q;rn f e;rn f u;rn f p;v]) eq_refl(move _ Q)(move _ E)
   (move_model _ _ _ _ _ move M)(move_mass _ _ _ _ _ _ _ _ move X,(C,tt))).
 - exact N.
 - apply ArithmeticAdditionOrder.right_monotone,hv.
 - eapply widen;[exact ml|apply right_le].
 - eapply widen;[exact tj|apply right_le].
Qed.
Lemma application_paid G V K x q d s e v p u h l xs ds mid paid ys es m j
 (M:derives G(assume V K))(Q:raw_fit G V q)(E:raw_fit G V(pair_term x(pair_term e v)))
 (L:derives G(fn(width V)K true(pair_term x q)d mid paid ys es e))
 (T:derives G(fn(width V)K false x s xs ds mid paid v))
 (F:derives G(ask K(width V)(fm true q p)))
 (C:derives G(cost(width V)K true(pair_term x q)d(mass_arrow u p)h))
 (S:derives G(cost(width V)K false x s u l))(B:derives G(cost(width V)K false xs ds m j)):
 derives G(out(width V) K true q(pair_term x(pair_term e v))ys es p(cost_app p h l)m j).
Proof.
 eapply(compose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L T C S B);
 intros J f h' l' n t move A D N h0 l0 mn jt;rewrite out_ren.
 eapply pack with (h:=cost_app(rn f p) h' l')(l:=n)(v:=t).
 - exact(put J (rn f V)(rn f K) true (rn f q)(pair_term(rn f x)(pair_term(rn f e)(rn f v)))
   (rn f p)(cost_app(rn f p)h' l') application(regs[rn f q;rn f x;rn f e;rn f v;rn f p;rn f u;h';l']) eq_refl(move _ Q)(move _ E)
   (move_model _ _ _ _ _ move M)(move_mass _ _ _ _ _ _ _ _ move F,(A,(D,tt)))).
 - exact N.
 - apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.monotone;assumption.
 - eapply widen;[exact mn|apply right_le].
 - eapply widen;[exact jt|apply right_le].
Qed.
Lemma cons_paid G V K q x d s e v p u h l xs ds mid paid ys es m j
 (M:derives G(assume V K))(Q:raw_fit G V(pair_term q x))(E:raw_fit G V(pair_term e v))
 (L:derives G(fn(width V)K true q d mid paid ys es e))(T:derives G(fn(width V)K false x s xs ds mid paid v))
 (C:derives G(cost(width V)K true q d p h))(S:derives G(cost(width V)K false x s u l))
 (B:derives G(cost(width V)K false xs ds m j)):
 derives G(out(width V)K false(pair_term q x)(pair_term e v)ys es(Add p u)(Add h l)m j).
Proof.
 eapply(compose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L T C S B);
 intros J f h' l' n t move A D N h0 l0 mn jt;rewrite out_ren.
 eapply pack with (h:=Add h' l')(l:=n)(v:=t).
 - exact(put J (rn f V)(rn f K) false(pair_term(rn f q)(rn f x))(pair_term(rn f e)(rn f v))
    (Add(rn f p)(rn f u))(Add h' l') more_args(regs[rn f q;rn f x;rn f e;rn f v;rn f p;rn f u;h';l']) eq_refl(move _ Q)(move _ E)
    (move_model _ _ _ _ _ move M)(A,(D,tt))).
 - exact N.
 - apply ArithmeticAdditionOrder.monotone;assumption.
 - exact mn.
 - exact jt.
Qed.
Lemma lam_input G V K x q d e p k xs ds ys es m j
 (M:derives G(assume V K))(Q:raw_fit G V(pair_term x q))(E:raw_fit G V(unary CAbstraction e))
 (H:derives G(fn(width V)K true q d xs ds ys es e))(R:derives G(cost(width V)K true(pair_term x q)(unary CAbstraction d)p k))
 (B:derives G(cost(width V) K false xs ds m j)):
 derives G(out(width V) K true(pair_term x q)(unary CAbstraction e)ys es p k m j).
Proof.
 eapply(lambda_row _ _ _ _ _ _ _ _ _ M R);intros J f u v h move X Y ep ek;rewrite out_ren.
 eapply regroup;[exact ep|exact ek|];eapply lambda_paid;
 [exact(move_model _ _ _ _ _ move M)|exact(move _ Q)|exact(move _ E)|move_fn move H|exact X|exact Y|move_cost move B].
Qed.
Lemma app_input G V K x q d s e v p k xs ds mid paid ys es m j
 (M:derives G(assume V K))(Q:raw_fit G V q)(E:raw_fit G V(pair_term x(pair_term e v)))(guard:derives G(Not(Eq marker x)))
 (L:derives G(fn(width V)K true(pair_term x q)d mid paid ys es e))
 (T:derives G(fn(width V)K false x s xs ds mid paid v))
 (C:derives G(cost(width V)K true q(pair_term x(pair_term d s))p k))(B:derives G(cost(width V)K false xs ds m j)):
 derives G(out(width V)K true q(pair_term x(pair_term e v))ys es p k m j).
Proof. eapply(app_row _ _ _ _ _ _ _ _ _ _ M guard C);intros J f u z h l move F A D ep ek;rewrite out_ren.
 eapply regroup;[exact ep|exact ek|];eapply application_paid;
 [exact(move_model _ _ _ _ _ move M)|exact(move _ Q)|exact(move _ E)|move_fn move L|move_fn move T|exact F|exact A|exact D|move_cost move B].
Qed.
Lemma cons_input G V K q x d s e v p k xs ds mid paid ys es m j
 (M:derives G(assume V K))(Q:raw_fit G V(pair_term q x))(E:raw_fit G V(pair_term e v))
 (L:derives G(fn(width V)K true q d mid paid ys es e))(T:derives G(fn(width V)K false x s xs ds mid paid v))
 (C:derives G(cost(width V)K false(pair_term q x)(pair_term d s)p k))(B:derives G(cost(width V)K false xs ds m j)):
 derives G(out(width V)K false(pair_term q x)(pair_term e v)ys es p k m j).
Proof. eapply(cons_row _ _ _ _ _ _ _ _ _ _ M C);intros J f z u h l move A D ep ek;rewrite out_ren.
 eapply regroup;[exact ep|exact ek|];eapply cons_paid;
 [exact(move_model _ _ _ _ _ move M)|exact(move _ Q)|exact(move _ E)|move_fn move L|move_fn move T|exact A|exact D|move_cost move B].
Qed.
