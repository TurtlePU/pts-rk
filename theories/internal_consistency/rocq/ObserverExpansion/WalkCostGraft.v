(** Price the complete expanded witness written by an empty-bank tree Walk.
    This table has one polynomial field ceiling in the Walk width. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkCost.
From ObserverExpansion Require CostGraft WalkProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStructuralCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation nilc:= (atom GEmpty).
Definition space V:=pair_term(pair_term V V)(pair_term(unary CAbstraction V)V).
Definition cap k:=Succ(Mul k(numeral 5)).
Lemma diagonal G k:derives G(Eq(CostGraft.total k k k k)(cap k)).
Proof.
 unfold CostGraft.total,cost_app,mass_arrow,cap.
 eapply ArithmeticEquality.transitivity;[apply addition_right,addition_left,ArithmeticSuccessorDeductions.left_successor|].
 eapply ArithmeticEquality.transitivity;[apply addition_right,ArithmeticSuccessorDeductions.left_successor|].
 eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|];apply successor.
 eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionOrder.commutative|];apply ArithmeticEquality.symmetry.
 do 4(eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_successor|];apply addition_left).
 apply ArithmeticMultiplicationLaws.one_right.
Qed.
Lemma price G p m h j k (P:raw_fit G k p)(M:raw_fit G k m)(H:raw_fit G k h)(J:raw_fit G k j):
 raw_fit G(cap k)(CostGraft.total p m h j).
Proof. eapply right_equality;[apply diagonal|];unfold CostGraft.total,cost_app,mass_arrow;
 repeat first[assumption|apply ArithmeticAdditionOrder.monotone|apply ArithmeticSuccessorDeductions.successor_monotone]. Qed.
Local Abbreviation pairmono:=ArithmeticStructuralCallBounds.pair_monotone.
Local Abbreviation lfit:=ArithmeticPairDeductions.left_bound.
Local Abbreviation rfit:=ArithmeticPairDeductions.right_bound.
Local Ltac component bound:=apply ArithmeticCallBounds.forget_successor,bound.
Lemma fits G V:raw_fit G(space V)V.
Proof. eapply transitive with (t:=pair_term V V);[component lfit|component lfit]. Qed.
Lemma graft_at G V B0 K q ys es e p l h j
 (M:derives G(assume B0 K))(Wide:raw_fit G B0(space V))(Q:raw_fit G V q)(Y:raw_fit G V ys)(S:raw_fit G V es)(E:raw_fit G V e)
 (D:derives G(cost(width B0)K true q e p h))(B:derives G(cost(width B0)K false ys es l j)):
 derives G(cost(width B0)K true q(CostGraft.witness ys e es)p(CostGraft.total p l h j)).
Proof.
 pose proof(WalkMass.project _ _ _ true _ _ _ _ M D) as F;pose proof(WalkMass.project _ _ _ false _ _ _ _ M B) as A.
 assert(LL:raw_fit G(space V)(pair_term ys q)) by (eapply transitive;[apply pairmono;[exact Y|exact Q]|component lfit]).
 assert(uu:raw_fit G (unary CAbstraction V)(unary CAbstraction e)) by (apply pairmono;[apply reflexive|exact E]).
 assert(LR:raw_fit G(space V)(unary CAbstraction e)) by
 (eapply transitive;[exact uu|];eapply transitive with(t:=pair_term(unary CAbstraction V)V);[component lfit|component rfit]).
 pose proof(put _ _ _ true(pair_term ys q)(unary CAbstraction e)(mass_arrow l p)(Add(mass_arrow l p)h)
 lambda(regs[ys;q;e;l;p;h]) eq_refl (transitive _ _ _ _ LL Wide)(transitive _ _ _ _ LR Wide) M (A,(D,tt))) as L.
 eapply(put _ _ _ true q(CostGraft.witness ys e es)p(CostGraft.total p l h j) application
 (regs[q;ys;unary CAbstraction e;es;p;l;Add(mass_arrow l p)h;j]) eq_refl);[eapply transitive;[exact Q|eapply transitive;[apply fits|exact Wide]]|
 eapply transitive;[|exact Wide];unfold CostGraft.witness,space;apply pairmono;[eapply transitive;[exact Y|component lfit]|apply pairmono;assumption]|exact M|exact(F,(L,(B,tt)))].
Qed.
Lemma graft G V K q ys es e p l h j
 (M:derives G(assume(space V)K))(Q:raw_fit G V q)(Y:raw_fit G V ys)(S:raw_fit G V es)(E:raw_fit G V e)
 (D:derives G(cost(width(space V))K true q e p h))(B:derives G(cost(width(space V))K false ys es l j)):
 derives G(cost(width(space V))K true q(CostGraft.witness ys e es)p(CostGraft.total p l h j)).
Proof. eapply graft_at;[exact M|apply reflexive|exact Q|exact Y|exact S|exact E|exact D|exact B]. Qed.
Definition bounded_weight U K q d p n:=Payment.witness U K n Tree [q;d;p].
Theorem from_walk_at G V B0 H R W K a b q d ys es e p k
 (M:derives G(WalkProgram.model V R W H))(N:derives G(assume B0 K))(Wide:raw_fit G B0(space V))
 (walk:derives G(ask H V(WalkProgram.row true a b q d nilc nilc ys es e)))
 (input:derives G(cost(width B0)K true q d p k)):
 derives G(bounded_weight(width B0)K q(CostGraft.witness ys e es)p(cap k)).
Proof.
 pose proof(within _ _ _ _ _ 4 walk) as nil_fit.
 assert(empty_fit:raw_fit G B0 nilc) by (eapply transitive;[exact nil_fit|eapply transitive;[apply fits|exact Wide]]).
 pose proof(put _ _ _ false nilc nilc Zero Zero no_args Var eq_refl empty_fit empty_fit N tt) as empty_bank.
 pose proof(quantitative_at _ _ _ _ _ _ _ true _ _ _ _ _ _ _ _ _ _ _ _ _ M N (transitive _ _ _ _ (fits G V) Wide) walk input empty_bank) as O.
 pose proof(and_left _ _ _(and_right _ _ _(weight_bounds _ _ _ true _ _ _ _ N input))) as pk.
 pose proof(within _ _ _ _ _ 2 walk) as Q;pose proof(within _ _ _ _ _ 6 walk) as Y;
 pose proof(within _ _ _ _ _ 7 walk) as S0;pose proof(within _ _ _ _ _ 8 walk) as E.
 eapply(open_out _ _ _ _ _ _ _ _ _ _ _ _ _ O);intros J f h l j move D B hk ml tj.
 unfold bounded_weight;rewrite witness_ren;cbn [map].
 eapply give with (k:=CostGraft.total(rn f p)l h j).
 - apply price;[exact(move _ pk)|eapply right_equality;[apply ArithmeticAdditionOrder.left_zero|exact ml]|
 exact hk|eapply right_equality;[apply ArithmeticAdditionOrder.left_zero|exact tj]].
 - exact(graft_at J (rn f V)(rn f B0)(rn f K)(rn f q)(rn f ys)(rn f es)(rn f e)(rn f p)l h j
 (move_model _ _ _ _ _ move N)(move _ Wide)(move _ Q)(move _ Y)(move _ S0)(move _ E)D B).
Qed.
Theorem from_walk G V H R W K a b q d ys es e p k
 (M:derives G(WalkProgram.model V R W H))(N:derives G(assume(space V)K))
 (walk:derives G(ask H V(WalkProgram.row true a b q d nilc nilc ys es e)))
 (input:derives G(cost(width(space V))K true q d p k)):
 derives G(bounded_weight(width(space V))K q(CostGraft.witness ys e es)p(cap k)).
Proof. eapply from_walk_at;[exact M|exact N|apply reflexive|exact walk|exact input]. Qed.
Print Assumptions from_walk_at.
Print Assumptions from_walk.
