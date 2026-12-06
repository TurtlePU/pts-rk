(** Price the original firing site before generation. The four tickets refer
    to the selected typing and signed keys of its two physical children. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticDigitBounds ArithmeticTermTowerBounds
 ArithmeticSuccessorDeductions ArithmeticMultiplicationOrder ArithmeticMultiplicationLaws.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptPricedReturn Require Heights.
From ManuscriptHitPricedStart Require Wires.
From ManuscriptHitSite Require Site.
From ManuscriptPassCertificateCost Require Double Composition.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G x y:=(derives G(Le x y)).
Definition height(e a:env):=Heights.pool(e 20)(a 9)(a 10).
Lemma entering G e a:le G (e 20)(height e a).
Proof.
 eapply transitive;[|apply Heights.operator].
 eapply transitive with(t:=Composition.factor(e 20)).
 - eapply transitive;[apply successor_right,reflexive|apply ArithmeticDigitBounds.extend_left].
 - eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|].
   apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticSuccessorDeductions.successor_monotone,zero.
Qed.

Definition data (a:env) F U op arg ef eu:=
 [a 0;a 1;a 2;a 3;a 4;a 5;a 6;a 7;a 8;a 9;a 10;a 11;a 12;a 13;a 14;
  TypingProgram.ap(a 7)(a 8);HitTyping.product a;HitTyping.app_cert a;F;U;op;arg;ef;eu].
Fixpoint caps (b:term)(xs:list term) : formula :=
 match xs with []=>Eq Zero Zero | x::rest=>And(Le x b)(caps b rest) end.
Lemma member G b xs i t (found:nth_error xs i=Some t)(p:derives G(caps b xs)):le G t b.
Proof.
 revert i found;induction xs as [|x rest ih];intros [|i] found;cbn in found;try discriminate.
 - injection found as <-;exact(and_left _ _ _ p).
 - exact(ih(and_right _ _ _ p)i found).
Qed.
Definition result (e a:env) F U op arg ef eu:=
 And(fact(e 11)(Succ(e 10))Substitute[Zero;a 8;a 6;a 14])
 (caps(Q(height e a))(data a F U op arg ef eu)).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem from_hit G e a fn arg h v F L U N x y cf cu c op val ef eu
 (base:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (hit:HitTyping.site G e a h v F L U N x y cf cu c)
 (f:derives G(Site.child fn(a 0)(a 1)(a 2)op F L(HitTyping.product a)(a 13)))
 (u:derives G(Site.child arg(a 0)(a 1)(a 2)val U N(a 5)(a 11)))
 (ft:derives G(Composition.ticket(e 20)(a 9)op))(ut:derives G(Composition.ticket(e 20)(a 10)val))
 (fe:derives G(Composition.ticket(e 20)(a 9)ef))(ue:derives G(Composition.ticket(e 20)(a 10)eu)):
 derives G(result e a F U op val ef eu).
Proof.
 pose(orig:=HitTyping.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit).
 pose(cut:=orig 3 _ _ eq_refl).
 pose(whole:=and_left _ _ _(HitTyping.whole _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit)).
 pose(oper:=and_left _ _ _(HitTyping.operator _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit)).
 pose(operand:=and_left _ _ _(HitTyping.operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit)).
 pose(W:=Wires.operator G e a fn h v F L U N x y cf cu c op base hit f).
 pose(V:=Wires.operand G e a arg h v F L U N x y cf cu c val base hit u).
 pose(z:=height e a).
 pose(pool:=entering G e a).
 assert(cost:le G (e 12)z)by(eapply transitive;[|exact pool];part fund).
 assert(raw:le G (e 10)z)by(eapply transitive;[|exact pool];part fund).
 pose(six:=transitive _ _ _ _ cost(ArithmeticTermTowerBounds.increasing 2 G z)).
 pose(raw':=transitive _ _ _ _ raw(ArithmeticTermTowerBounds.increasing 2 G z)).
 pose(field:=fun k xs i (p:derives G(fact(e 13)(Succ(e 12))k xs))=>
  transitive _ _ _ _ (Workspace.field _ _ _ _ _ i p)six).
 pose(aux:=fun k xs i (p:derives G(fact(e 11)(Succ(e 10))k xs))=>
  transitive _ _ _ _ (Workspace.field _ _ _ _ _ i p)raw').
 pose(fp:=Double.mono G _ _ (Heights.operator G(e 20)(a 9)(a 10))).
 pose(up:=Double.mono G _ _ (Heights.operand G(e 20)(a 9)(a 10))).
 apply and_intro;[exact cut|].
 unfold data;cbn [caps].
 repeat apply and_intro.
 all:first[apply eq_reflexivity|exact(field _ _ 0 whole)|exact(field _ _ 1 whole)|exact(field _ _ 2 whole)
 |exact(aux _ _ 0(orig 0 _ _ eq_refl))|exact(aux _ _ 0(orig 1 _ _ eq_refl))
 |exact(field _ _ 5 operand)|exact(aux _ _ 2 cut)|exact(field _ _ 4 oper)|exact(field _ _ 4 operand)
 |exact(field _ _ 3 oper)|exact(field _ _ 3 operand)|exact(field _ _ 6 operand)
 |exact(field _ _ 6 whole)|exact(field _ _ 6 oper)|exact(field _ _ 5 whole)
 |exact(field _ _ 4 whole)|exact(field _ _ 5 oper)|exact(field _ _ 3 whole)
 |exact(transitive _ _ _ _ W(Double.mono _ _ _ cost))|exact(transitive _ _ _ _ V(Double.mono _ _ _ cost))
 |exact(transitive _ _ _ _ ft fp)|exact(transitive _ _ _ _ ut up)
 |exact(transitive _ _ _ _ fe fp)|exact(transitive _ _ _ _ ue up)].
Qed.
Print Assumptions from_hit.
