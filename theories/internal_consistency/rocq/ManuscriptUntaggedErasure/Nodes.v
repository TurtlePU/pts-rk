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
From ManuscriptUntaggedErasure Require Leaves.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag.
Local Abbreviation next:=ArithmeticBinaryConstructors.next.
Local Abbreviation mode:=UntaggedNodes.mode_shape.
Definition input q(a:env):=binary(tag q)(a 1)(a 2).
Definition full q(a:env):=Untagged.target(mode q)(a 3)(a 4).
Definition answer q e a:=result e(a 0)(input q a)(full q a).
Lemma answer_ren q e a f:rename_formula f(answer q e a)=answer q (act f e)(act f a).
Proof. unfold answer,input,full;rewrite result_ren,ArithmeticBinaryConstructors.binary_rename;
 destruct q;cbn [mode Untagged.target];unfold TypingProgram.prod,TypingProgram.ap,TypingProgram.sort;
 repeat first[rewrite RawViews.form_ren|rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename];reflexivity. Qed.
Record site G e q a:Type:= {
 frame:derives G(models e);
 depth:derives G(Le(a 0)(A e)); physical:derives G(Le(input q a)(e 1));
 small_fields:Workspace.small G a(A e);
 left_row:derives G(ready e(a 0)(a 1)(a 3)(a 5));
 right_row:derives G(ready e(next q(a 0))(a 2)(a 4)(a 6))
}.
Arguments frame {_ _ _ _}. Arguments small_fields {_ _ _ _}. Arguments depth {_ _ _ _}.
Arguments physical {_ _ _ _}. Arguments left_row {_ _ _ _}. Arguments right_row {_ _ _ _}.
Lemma move_site G J f e q a (m:mv G J f)(site0:site G e q a):site J(act f e)q(act f a).
Proof.
 constructor.
 - pose proof(m _ (frame site0))as P;rewrite models_ren in P;exact P.
 - pose proof(m _ (depth site0))as P;cbn [rename_formula]in P;rewrite A_ren in P;exact P.
 - pose proof(m _ (physical site0))as P;cbn [rename_formula]in P;unfold input in P;rewrite ArithmeticBinaryConstructors.binary_rename in P;exact P.
 - intro j;pose proof(m _ (small_fields site0 j))as P;cbn [rename_formula]in P;rewrite A_ren in P;exact P.
 - pose proof(m _ (left_row site0))as P;rewrite ready_ren in P;exact P.
 - pose proof(m _ (right_row site0))as P;rewrite ready_ren,ArithmeticBinaryConstructors.next_rename in P;exact P.
Qed.
Definition regs(a:env)i:=nth i[a 0;a 3;a 4;a 5;a 6]Zero.
Lemma registers G e q a (C:site G e q a):Workspace.small G(regs a)(B e).
Proof. intros [|[|[|[|[|j]]]]];unfold regs;cbn [nth];first[apply(promote _ e), (small_fields C)|destruct j;apply zero]. Qed.
Lemma output_price G e q a w (C:site G e q a)(paid:derives G(Storage.paid(input q a)w)):derives G(Le w(B e)).
Proof. exact(promote _ e _ (paid_bound _ _ _ _ _ (physical C)paid)). Qed.
Lemma full_price G e q a(C:site G e q a):derives G(Le(full q a)(B e)).
Proof. destruct q;[exact(Workspace.pay G (TypingProgram.prod(nc 0)(nc 0)(Var 3)(Var 4))a(A e) ltac:(vm_compute;lia)(small_fields C))|
 exact(Workspace.pay G(lam(Var 3)(Var 4))a(A e)ltac:(vm_compute;lia)(small_fields C))|
 exact(Workspace.pay G(ap(Var 3)(Var 4))a(A e)ltac:(vm_compute;lia)(small_fields C))]. Qed.
Theorem application G e a (C:site G e ArithmeticBinaryConstructors.AppNode a):derives G(answer ArithmeticBinaryConstructors.AppNode e a).
Proof.
 pose(M:=frame C);pose(L:=left_row C);pose(R:=right_row C).
 pose(paid:=ErasureStorage.app_paid G _ _ _ _ (r _ _ _(r _ _ _ L))(r _ _ _(r _ _ _ R))).
 apply(store _ _ _ _ _ (ap(a 5)(a 6))),and_intro.
 - apply(Services.install G e erase_app(regs a));[cbn;intuition|exact M|exact(registers _ _ _ _ C)| |apply eq_reflexivity|apply eq_reflexivity|exact(full_price _ _ _ _ C)|exact(output_price _ _ _ _ _ C paid)].
   exact(and_intro _ _ _(l _ _ _ L)(and_intro _ _ _(l _ _ _ R)(eq_reflexivity _ _))).
 - apply and_intro;[|exact paid]. eapply(ChurchScope.node G (B e)_ _(raw _ _ M)(raw_room _ _ M)ArithmeticBinaryConstructors.AppNode);
   [exact(promote _ e _ (depth C))|exact(output_price _ _ _ _ _ C paid)|exact(l _ _ _ (r _ _ _ L))|exact(l _ _ _ (r _ _ _ R))].
Qed.
Theorem lambda G e a (C:site G e ArithmeticBinaryConstructors.LamNode a):derives G(answer ArithmeticBinaryConstructors.LamNode e a).
Proof.
 pose(M:=frame C);pose(L:=left_row C);pose(R:=right_row C).
 pose(paid:=ErasureStorage.lam_paid G (a 1)(a 2)(a 6)(r _ _ _(r _ _ _ R))).
 apply(store _ _ _ _ _ (lam dummy(a 6))),and_intro.
 - apply(Services.install G e erase_lam(regs a));[cbn;intuition|exact M|exact(registers _ _ _ _ C)| |apply eq_reflexivity|apply eq_reflexivity|exact(full_price _ _ _ _ C)|exact(output_price _ _ _ _ _ C paid)].
   exact(and_intro _ _ _(l _ _ _ L)(and_intro _ _ _(l _ _ _ R)(eq_reflexivity _ _))).
 - apply and_intro;[|exact paid]. pose(d:=promote _ e _ (depth C)).
   eapply(ChurchScope.node G (B e)_ _(raw _ _ M)(raw_room _ _ M)ArithmeticBinaryConstructors.LamNode);
   [exact d|exact(output_price _ _ _ _ _ C paid)|exact(Leaves.dummy_scope _ _ _ M d)|exact(l _ _ _ (r _ _ _ R))].
Qed.
