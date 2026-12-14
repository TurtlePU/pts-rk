(** Realize the very three Walk outputs in a scratch observer and write the
    literal lambda/application graft. The table only reads the original checker. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require WalkEnv WalkView WalkPaidSpec WalkPaid WalkBodySpec WalkReplay Rows Redex CostGraft WalkProgram.
From ManuscriptObservationCost Require Import CostProgram.
From ObserverSubstitution Require Import ShiftResources ShiftLookup.
From PTSrk.FiniteObservations Require Import ObservationProgram.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic ElementaryArithmeticSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTreeCodes ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticTermTowerBounds ArithmeticCallSyntax StructuralCodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation I t:=(iterate 500 t).
Local Abbreviation nilc:=(atom GEmpty).
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation app:=(binary TApp).
Definition pool B X:=I(pair_term B X).
Definition width V B X:=pair_term(ceiling(Tables Zero Zero V Zero Zero Zero(pool B X)))(I(pool B X)).
Definition parameters W R V H X K T S B a E u : env:=fun j=>nth j [X;K;R;W;V;H;T;S;pool B X;a;E;u] Zero.
Lemma room G V B X T (h:derives G(Le(width V B X)T)):Rows.room G T (pool B X).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact h]. Qed.
Theorem from_walk G W R V H X K T S B a E A b u y q d ys es e
 (raw:derives G(model W R(Succ W)))(old:derives G(ObservationProgram.model V R(Succ W)H))
 (wm:derives G(WalkProgram.model X R W K))(dest:derives G(ObservationProgram.model T R(Succ W)S))
 (wfit:derives G(Le W B))(vfit:derives G(Le V B))(ann:derives G(Le A B))(space:derives G(Le(width V B X)T))
 (cut:derives G(fact R(Succ W)Substitute[Zero;u;b;y]))(obs:derives G(fact H(Succ V)Tree[a;E;y;q;d]))
 (formed:derives G(fact S(Succ T)Scope[q]))(walk:derives G(ask K X(WalkProgram.row true Zero b q d nilc nilc ys es e))):
 derives G(Redex.parts T S a E A b u q ys e es).
Proof.
 pose(z:=parameters W R V H X K T S B a E u). pose(Q:=WalkEnv.P z).
 pose(BC:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.left_bound G B X)).
 pose(XC:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.right_bound G B X)).
 pose(C:=pair_term B X). pose(BP:=transitive _ _ _ _ BC (increasing 500 G C));pose(XP:=transitive _ _ _ _ XC (increasing 500 G C)).
 pose(pr:=room _ _ _ _ _ space).
 assert(fields:Rows.fits G C [a;E;A;b;u;q;ys;es;e]).
 { cbn [Rows.fits];repeat split;first[exact tt|eapply transitive;[first[exact(Rows.within _ _ _ _ _ 6 walk)|exact(Rows.within _ _ _ _ _ 7 walk)|exact(Rows.within _ _ _ _ _ 8 walk)]|exact XC]|
 eapply transitive;[exact ann|exact BC]|eapply transitive;[first[exact(Rows.within _ _ _ _ _ 0 obs)|exact(Rows.within _ _ _ _ _ 1 obs)|exact(Rows.within _ _ _ _ _ 3 obs)]|eapply transitive;[exact vfit|exact BC]]|
 eapply transitive;[first[exact(Rows.within _ _ _ _ _ 1 cut)|exact(Rows.within _ _ _ _ _ 2 cut)]|eapply transitive;[exact wfit|exact BC]]]. }
 assert(mp:derives G(models Q)).
 { unfold models;repeat first[exact raw|exact old|exact dest|apply and_intro|
 eapply transitive;[first[exact wfit|exact vfit]|exact BP]|
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact space]]. }
 assert(M:derives G(WalkEnv.setup z)).
 { unfold WalkEnv.setup;apply and_intro;[exact mp|apply and_intro;[exact XP|apply and_intro;[exact pr|]]].
 repeat first[apply and_intro|eapply transitive;[first[exact(Rows.field_at _ _ _ 0 fields)|exact(Rows.field_at _ _ _ 1 fields)|exact(Rows.field_at _ _ _ 4 fields)]|apply increasing]]. }
 assert(X0:derives G(WalkEnv.paid z nilc nilc)).
 { apply and_intro;[eapply(Rows.nil_domain _ _ R(Succ W) _ (pool B X));[exact dest|exact pr|exact tt]|
 eapply(Rows.nil_args _ _ R(Succ W) _ (pool B X));[exact dest|exact pr|]].
 cbn [Rows.fits];repeat split;first[exact tt|component M]. }
 pose(bank:=WalkPaidSpec.use_action _ z true Zero b q d nilc nilc ys es E u y M
 (WalkPaid.operands _ z true _ _ _ _ _ _ _ _ _ M wm walk) cut obs formed (WalkEnv.root_pull _ z) X0).
 assert(F:derives G(fits Q E (cell E ys))).
 { apply seed;Rows.charge G C [a;E;A;b;u;q;ys;es;e] fields (cell(Var 1)(Var 6)). }
 pose(body:=WalkBodySpec.use_action _ z true Zero b q d ys e E u y (cell E ys) M
 (WalkReplay.body _ z true _ _ _ _ _ _ _ _ _ M wm walk) cut obs F
 (ShiftLookup.base _ Q E ys mp)(WalkEnv.base_acc _ z E ys M)).
 Ltac atomic G C a E A b u q ys es e vals:=cbn [Rows.fits];repeat split;first[exact tt|
 eapply transitive;[first[exact(Rows.field_at _ _ _ 0 vals)|exact(Rows.field_at _ _ _ 1 vals)|exact(Rows.field_at _ _ _ 2 vals)|
 exact(Rows.field_at _ _ _ 3 vals)|exact(Rows.field_at _ _ _ 4 vals)|exact(Rows.field_at _ _ _ 5 vals)|exact(Rows.field_at _ _ _ 6 vals)|
 exact(Rows.field_at _ _ _ 7 vals)|exact(Rows.field_at _ _ _ 8 vals)]|apply increasing]|
 Rows.charge G C [a;E;A;b;u;q;ys;es;e] vals (lam(Var 2)(Var 3))|Rows.charge G C [a;E;A;b;u;q;ys;es;e] vals (unary CAbstraction(Var 8))].
 assert(fn:derives G(fact S(Succ T)Tree[a;E;lam A b;pair_term ys q;unary CAbstraction e])).
 { eapply(Rows.abstraction _ _ R(Succ W) _ (pool B X));[exact dest|exact pr|atomic G C a E A b u q ys es e fields|exact body]. }
 unfold Redex.parts;apply and_intro;[exact(and_left _ _ _ bank)|apply and_intro;[exact(and_right _ _ _ bank)|apply and_intro;[exact body|]]].
 eapply(Rows.application _ _ R(Succ W) _ (pool B X));[exact dest|exact pr|atomic G C a E A b u q ys es e fields|exact(and_left _ _ _ bank)|exact fn|exact(and_right _ _ _ bank)].
Qed.
Print Assumptions from_walk.
