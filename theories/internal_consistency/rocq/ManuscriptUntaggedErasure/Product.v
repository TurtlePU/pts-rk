From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticTermTowerBounds ArithmeticNumericFiniteModel ArithmeticArgumentPruning ArithmeticNumericEnvelopes ArithmeticPairSquaring ArithmeticSourceModelWitnesses.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticPass Require Import Workspace RawViews.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptSourceCoherence Require Untagged UntaggedNodes UntaggedView.
From ManuscriptUntaggedErasure Require Import Window Services ChurchScope ErasureStorage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
From ManuscriptUntaggedErasure Require Import Nodes Leaves.
Local Abbreviation pi:=ArithmeticBinaryConstructors.PiNode.
Definition pi_regs(a:env)u v j:=nth j[a 0;nc 0;nc 0;a 3;a 4;Zero;Zero;nc 3;nc 3;a 5;a 6;u;v]Zero.
Lemma finish G e a u v (C:site G e pi a)
 (L:derives G(Le u(ArithmeticPairSquaring.square(a 5))))
 (R:derives G(Le v(ArithmeticPairSquaring.square(lam dummy(a 6)))))
 (sl:derives G(fact(e 6)(Succ(e 5))Shift[Zero;a 5;u]))
 (sr:derives G(fact(e 6)(Succ(e 5))Shift[Zero;lam dummy(a 6);v]))
 (su:derives G(sc(e 5)(e 6)(Succ(a 0))u))(sv:derives G(sc(e 5)(e 6)(Succ(a 0))v)):derives G(answer pi e a).
Proof.
 pose(M:=frame C);pose(left:=left_row C);pose(right:=right_row C).
 pose(paid:=ErasureStorage.pi_paid _ _ _ _ _ _ _ (r _ _ _(r _ _ _ left))(r _ _ _(r _ _ _ right))L R).
 assert(lim:derives G(Le u(B e)))by(eapply transitive;[exact L|exact(Workspace.pay G(ArithmeticPairSquaring.square(Var 5))a(A e) ltac:(vm_compute;lia)(small_fields C))]).
 assert(rim:derives G(Le v(B e)))by(eapply transitive;[exact R|exact(Workspace.pay G(ArithmeticPairSquaring.square(lam dummy(Var 6)))a(A e) ltac:(vm_compute;lia)(small_fields C))]).
 assert(Bs:Workspace.small G(pi_regs a u v)(B e)).
 { unfold pi_regs. let j:=fresh in intro j;repeat first[solve[exact lim|exact rim|apply literal3|apply zero|apply(promote _ e),(small_fields C)]|
 destruct j as [|j];cbn [nth]]. }
 pose(n0:=fixed_digit _ _ 0 ltac:(lia) M);pose(n3:=fixed_digit _ _ 3 ltac:(lia) M).
 apply(store _ _ _ _ _ (pi_code(nc 3)(nc 3)u v)),and_intro.
 - apply(Services.install G e erase_pi(pi_regs a u v));[cbn;intuition|exact M|exact Bs| | |apply eq_reflexivity|exact(full_price _ _ _ _ C)|exact(output_price _ _ _ _ _ C paid)].
   + exact(and_intro _ _ _(l _ _ _ left)(and_intro _ _ _(l _ _ _ right)(eq_reflexivity _ _))).
   + repeat first[exact n0|exact n3|exact sl|exact sr|apply eq_reflexivity|apply and_intro].
 - apply and_intro;[|exact paid].
   exact(ChurchScope.tuple_row G(B e)_ _(raw _ _ M)(raw_room _ _ M)(a 0)(nc 0)(nc 3)(nc 3)u v
    Zero(numeral 3)(numeral 3)(next_depth _ e _ (depth C))(output_price _ _ _ _ _ C paid)n0 n3 n3 su sv).
Qed.
Local Lemma right_shift G e a u (C:site G e pi a)(L:derives G(Le u(ArithmeticPairSquaring.square(a 5))))
 (sl:derives G(fact(e 6)(Succ(e 5))Shift[Zero;a 5;u]))(su:derives G(sc(e 5)(e 6)(Succ(a 0))u)):derives G(answer pi e a).
Proof.
 pose(M:=frame C);pose(d:=promote _ e _ (depth C)).
 pose(bound:=Workspace.pay G(lam dummy(Var 6))a(A e)ltac:(vm_compute;lia)(small_fields C)).
 pose(scope:=ChurchScope.node G (B e)_ _(raw _ _ M)(raw_room _ _ M)ArithmeticBinaryConstructors.LamNode
   (a 0)dummy(a 6)d bound (dummy_scope _ e _ M d)(l _ _ _(r _ _ _(right_row C)))).
 eapply(Services.shift _ e (a 0)(lam dummy(a 6)) _ M d bound scope);intros J f move v rv sr sv.
 rewrite answer_ren.
 pose proof(move _ L)as lv;pose proof(move _ sl)as left;rewrite fact_rename in left.
 pose proof(move _ su)as ls;rewrite sc_ren in ls.
 unfold lam in rv,sr;rewrite ArithmeticBinaryConstructors.binary_rename in rv,sr.
 exact(finish _ (act f e)(act f a)(rn f u)v (move_site _ _ _ _ _ _ move C) lv rv left sr ls sv).
Qed.
Theorem product G e a (C:site G e pi a):derives G(answer pi e a).
Proof.
 eapply(Services.shift _ e _ _ _ (frame C)(promote _ e _ (depth C))(promote _ e _ (small_fields C 5))(l _ _ _(r _ _ _(left_row C)))).
 intros J f move u cap row sc;rewrite answer_ren.
 exact(right_shift _ _ _ u(move_site _ _ _ _ _ _ move C)cap row sc).
Qed.
Print Assumptions product.
