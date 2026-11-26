(** A one-depth table cannot certify an application inside a binder.
    This rules out using the initial copied application chart, by itself,
    as the hereditary source of every later physical offer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder
 ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQueryRead ArithmeticFusedSelectedQueryTable
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedOperandQuery ArithmeticFusedSelectedOperandLookup ArithmeticFusedOccurrenceCopyOffers ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyHead ArithmeticOccurrenceRouteAlternatives ArithmeticRankedRedexProgram ArithmeticSelectedStampWitness
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedQueryDepth.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation old:=ArithmeticFusedSelectedQueryTable.book. Local Abbreviation extra:=ArithmeticFusedSelectedOperandQuery.book.
Local Abbreviation Q:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation K:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Theorem depth G X w p n t l i j (O:derives G(old X w(p 29)))(B:derives G(extra X w(p 31)))(e:p 30=cap X w)(H:derives G(K Q true p n t l i j)):derives G(Eq n(w 3)).
Proof.
 eapply (ArithmeticFusedSelectedOperandLookup.split G X w p n t l i j _ B e H).
 - intros J m q;pose proof (m _ O) as base;rewrite ArithmeticInductionSyntax.rename_identity in base.
   eapply (ArithmeticFusedSelectedQueryRead.read J X w p true n t l i j _ base e q);intros L f s mz _ V;eapply and_left;exact V.
 - intros J f s m _ V;eapply and_left;exact V.
Qed.
Theorem application G X w p n x y l (O:derives G(old X w(p 29)))(B:derives G(extra X w(p 31)))(e:p 30=cap X w)
 (T:derives G(good Q p n(app x y)l)):derives G(Eq n(w 3)).
Proof.
 pose (offers:=and_left _ _ _ (ArithmeticFusedOccurrenceCopyTreeLive.origin _ _ _ _ _ _ T)).
 pose (row:=imp_elim _ _ _ offers (ArithmeticFusedOccurrenceCopyHead.shape_at G false(app x y)x y(eq_reflexivity _ _))).
 eapply ArithmeticOccurrenceRouteAlternatives.open_branch;[exact row|].
 intros J f s m _ result;pose proof (m _ O) as oo;rewrite ArithmeticFusedSelectedQueryTable.book_ren in oo.
 pose proof (m _ B) as bb;rewrite ArithmeticFusedSelectedOperandQuery.book_ren in bb.
 eapply (depth J (ren f X)(act f w)(act f p)(rn f n)(s 0)(s 2)(s 6)(s 7));[exact oo|exact bb|unfold act;rewrite e,ArithmeticFusedSelectedQueryTable.cap_ren;reflexivity|eapply and_right;exact result].
Qed.
Theorem below_binder G X w p A x y g i l r (O:derives G(old X w(p 29)))(B:derives G(extra X w(p 31)))(e:p 30=cap X w):
 derives G(Not(good Q p(w 3)(lam A(app x y))(bind g i l r))).
Proof.
 apply imp_intro;match goal with |-derives (?head::?G0) _=>pose (subtree:=ArithmeticFusedOccurrenceCopyTreeLive.children _ Q p true true (w 3)A(app x y)l r g i (here G0 head)) end.
 pose (impossible:=application _ X w p (Succ(w 3))x y r (under _ _ _ O)(under _ _ _ B)e(and_right _ _ _ subtree)).
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|eapply ArithmeticOrderDeductions.right_equality;[exact impossible|apply ArithmeticOrderDeductions.reflexive]].
Qed.
End ArithmeticFusedSelectedQueryDepth.
Print Assumptions ArithmeticFusedSelectedQueryDepth.below_binder.
