(** Join the selected body pair and forward body equation on one physical
    pass, including the erasures of the original and the processed lambda. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticContextInsertionSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Settings.
From ManuscriptPricedSubjectSite Require Fees.
From ManuscriptPassCertificateCost Require Double Composition.
From ManuscriptOuterWalk Require Answer.
From ManuscriptOuterNodes Require Board LambdaTyping Price Code Lift Finish.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Definition child(e a:env)t l q b d ep:=Answer.rows e(Succ(a 0))(TypingProgram.extend(a 1)(a 5))(TypingProgram.extend(a 2)(a 9))
 (a 8)(a 6)t l(a 7)(a 10)q b d ep.
Definition output e (a:env) x y:=Answer.result e(a 0)(a 1)(a 2)(Price.old a)(lam(a 5)(a 6))x y(LambdaTyping.classifier a)(a 11).
Lemma lambda_small G B A t (ann:le G A B)(body:le G t(Q B)):le G(lam A t)(it 768 B).
Proof.
 pose(reg:=SignedRows.regs[A;t]).
 assert(fit:Workspace.small G reg(Q B)).
 { intros [|[|i]];first[exact(transitive _ _ _ _ ann(ArithmeticTermTowerBounds.increasing 2 _ _))|exact body|destruct i;apply zero]. }
 pose(H:=Workspace.pay G (lam(Var 0)(Var 1))reg(Q B)ltac:(vm_compute;lia)fit).
 unfold lam in H;rewrite ArithmeticContextInsertionSyntax.binary_subst in H.
 eapply transitive;[exact H|];change(le G(it 256(it 2 B))(it 768 B)).
 rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Theorem write G e a marks b t l count q p r ep x y
 (m:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (parent:derives G(LambdaTyping.source e a marks))(old:LambdaTyping.before G e a)(raw:LambdaTyping.guards G e a)
 (pass:derives G(HitTyping.pass e(a 6)b t l count))(sub:derives G(child e a t l q p r ep))
 (X:derives G(Eq(lam(a 5)t)x))(Y:derives G(Eq(LambdaTyping.marks a l)y)):
 derives G(output e a x y).
Proof.
 pose(prev:=and_left _ _ _ sub).
 pose(edge:=and_left _ _ _(and_right _ _ _ sub)).
 pose(paid:=and_right _ _ _(and_right _ _ _ sub)).
 pose(installed:=LambdaTyping.write G e a marks b t l count q m fund parent old raw pass prev(and_left _ _ _ paid)).
 pose(oldty:=and_left _ _ _ parent). pose(newty:=and_left _ _ _(and_left _ _ _ installed)).
 pose(v:=e 20). pose(B:=it 768 v).
 pose(small:=fun i=>transitive _ _ _ _(Workspace.field _ _ _ _ _ i oldty)(Board.old_v _ _ fund)).
 pose(w:=Settings.raw _ _ m). pose(s:=Settings.dest_typing _ _ m).
 pose(ru:=Fees.raw_room _ _ fund). pose(rv:=Fees.six_room _ _ fund).
 pose(dn:=transitive _ _ _ _(small 0)(ArithmeticTermTowerBounds.increasing 768 G v)).
 pose(copy:=Board.copied G e m _ _ oldty).
 pose(dl:=transitive _ _ _ _(small 4)(ArithmeticTermTowerBounds.increasing 768 G v)).
 pose(A:=transitive _ _ _ _ (Price.member G CAbstraction(Price.slots a)2 _ eq_refl)(small 3)).
 pose(t0:=transitive _ _ _ _(LambdaTyping.wire G e a b t l count q m old pass prev)(Double.mono _ _ _(Board.old_v _ _ fund))).
 pose(dr:=lambda_small _ _ _ _ A t0).
 pose(L:=Code.literal G(e 2)(e 3)(e 6)(e 7)B _ _ _ _ _ _ _ _ _ w s copy(and_left _ _ _ edge)ru rv dn dl).
 pose(R:=Code.literal G(e 2)(e 3)(e 6)(e 7)B _ _ _ _ _ _ _ _ _ w s newty(and_left _ _ _(and_right _ _ _ edge))ru rv dn dr).
 pose(bill:=Price.lifted G v a).
 pose(limit:=transitive _ _ _ _ bill(transitive _ _ _ _ (Composition.width G v(Price.old a)v(reflexive _ _)(small 3))
   (ArithmeticTermTowerBounds.height_monotone 32 768 ltac:(lia)G v))).
 pose(path:=Lift.run G(e 2)(e 3)(e 6)(e 7)B(a 0)p r ep(Composition.weight v(a 8))
   w s(and_right _ _ _(and_right _ _ _ edge))(and_right _ _ _ paid)ru rv dn limit).
 exact(Finish.publish G e _ _ _ _ _ x y _ _ _ _ _ _ _ _ (and_left _ _ _ installed)L R path(and_right _ _ _ installed)bill X Y).
Qed.
Print Assumptions write.
