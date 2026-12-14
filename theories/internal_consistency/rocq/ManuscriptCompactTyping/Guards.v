(** Local six premises other than typing children. Hidden erasure endpoints
    are recovered from their full classifier or the physical signed certificate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticSuccessorDeductions ArithmeticTermTowerBounds ArithmeticExponentLaws.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptProbeTelescope Require WeakRows.
From ManuscriptOperandWeakening Require Install.
From ManuscriptErasureLifting Require Numbers.
From ManuscriptCompactContext Require Recovery Grade.
From ManuscriptCompactGuards Require Guards.
From ManuscriptCompactTyping Require InstallRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation op:=ArithmeticCheckerProgram.Rule.
Record models G (p:env) B:Type:=Models {
 oldraw:derives G(model(p 3)(p 2)(Succ(p 3))); oldsix:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1));
 raw:derives G(model(p 5)(p 6)(Succ(p 5))); six:derives G(TypingProgram.model(p 7)(p 6)(Succ(p 5))(p 8));
 ru:derives G(Le(it 400 B)(p 5)); rx:derives G(Le(it 400 B)(p 7)) }.
Lemma non_typing G p B k a (M:models G p B)(member:In k types)
 (fit:Install.fit G B (WeakRows.head k a))(physical:premises G(p 1)(Succ(p 0))(recursive_rows k a))
 (native:premises G(p 2)(Succ(p 3))(original k a)) i o xs (hit:nth_error(recursive_rows k a)i=Some(o,xs))
 (other:o<>op):derives G(fact(p 8)(Succ(p 7))o xs).
Proof.
 destruct M as [R H P L u x].
 pose(B1:=it 2 B);pose(up:=ArithmeticTermTowerBounds.increasing 2 G B).
 assert(cu:derives G(Le(it 290 B1)(p 5))).
 { unfold B1;rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[|exact u];apply ArithmeticTermTowerBounds.height_monotone;lia. }
 assert(cx:derives G(Le(it 290 B1)(p 7))).
 { unfold B1;rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[|exact x];apply ArithmeticTermTowerBounds.height_monotone;lia. }
 pose(store:=Guards.code G(p 0)(p 1)(p 3)(p 2)(p 5)(p 6)(p 7)(p 8)B1).
 pose(tree:=Guards.signed G(p 0)(p 1)(p 3)(p 2)(p 5)(p 6)(p 7)(p 8)B1).
 pose(ctx:=ManuscriptCompactContext.Recovery.copy G(p 0)(p 1)(p 3)(p 2)(p 5)(p 6)(p 7)(p 8)B).
 pose(grade:=ManuscriptCompactContext.Grade.copy G(p 0)(p 1)(p 3)(p 2)(p 5)(p 6)(p 7)(p 8)B).
 pose(uf:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 320 400 ltac:(lia) G B)u).
 pose(xf:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 320 400 ltac:(lia) G B)x).
 destruct k;cbn in member;try solve[exfalso;clear -member;intuition discriminate].
 all: pose(fields:=Install.at_field _ _ _ fit);pose(n:=fields 0);pose(den:=fields 1);pose(env:=fields 2);
  pose(grade0:=fields 6);pose(key:=fields 3);cbn [WeakRows.head head_row TypingProgram.typing snd nth] in key;
  lazymatch type of key with derives _ (Le(node ?tag ?vs)_)=>pose(slot:=fun j h=>InstallRows.slot G B tag vs j h key)end.
 all: pose(n0:=transitive _ _ _ _ n up);
  pose(sn:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ n)
   (transitive _ _ _ _ (ArithmeticExponentLaws.lower G B)(ArithmeticTermTowerBounds.increasing 1 G(Exp B)))).
 all: destruct i as [|[|[|[|i]]]];cbn in hit;try(destruct i;discriminate);try discriminate;
   injection hit as <- <-;try contradiction.
 all: first[exact(ctx _ _ _ R H P L uf xf n den env(physical 0 _ _ eq_refl))|
  exact(grade _ _ _ R H P L uf xf env (transitive _ _ _ _(Numbers.value _ _ _ _ _ R(native 0 _ _ eq_refl))(slot 0 ltac:(cbn;lia)))grade0(physical 1 _ _ eq_refl))|
  (eapply store;[exact R|exact H|exact P|exact L|exact cu|exact cx|first[exact n0|exact sn]|
   eapply transitive;[|exact up];first[exact(slot 2 ltac:(cbn;lia))|exact(slot 3 ltac:(cbn;lia))|
   exact(slot 0 ltac:(cbn;lia))|exact(slot 1 ltac:(cbn;lia))]|
   first[exact(physical 1 _ _ eq_refl)|exact(physical 2 _ _ eq_refl)]])|
  exact(tree _ _ _ _ R H P L cu cx n0(transitive _ _ _ _ (slot 3 ltac:(cbn;lia))up)(physical 3 _ _ eq_refl))].
Qed.
Print Assumptions non_typing.
