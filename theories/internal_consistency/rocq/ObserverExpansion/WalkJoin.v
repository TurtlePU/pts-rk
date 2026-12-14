From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkSteps.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticCallBounds ArithmeticPairDeductions ArithmeticPairSquaring
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation small z:=(ArithmeticTermTowerBounds.iterate 500 (cap z)).
Ltac in_fields H :=
 let rec look n xs:=lazymatch xs with _::?tail=>first [exact(Rows.field_at _ _ _ n H)|look (S n) tail] end in
 lazymatch type of H with Rows.fits _ _ ?xs=>look O xs end.
Lemma outputs G z tag k b q d i xs ds ys es e (S:derives G(start z i d xs ds))
 (P:derives G(WalkSyntax.point z tag k b q d i xs ds ys es e)):
 Rows.fits G (small z)[ys;es;e].
Proof. pose(l:=and_left _ _ _ S). split;[eapply fits_bank;[exact l|part 0 P]|split;[eapply fits_bank;[exact l|part 1 P]|split;[|exact tt]]].
 eapply fits_body;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact l]|part 2 P].
Qed.
Lemma lambda G z k A b dom q d i xs ds ys es e (M:reserve G z)
 (S:derives G(start z i (unary CAbstraction d) xs ds))
 (P:derives G(WalkSyntax.point z true (Succ k)b q d i xs ds ys es e))
 (sizes:Rows.fits G(z 7)[k;A;b;dom;q;d]):
 derives G(result z true k (binary TLam A b)(pair_term dom q)(unary CAbstraction d)i xs ds).
Proof. pose(l:=ArithmeticPairDeductions.right_bound G (atom CAbstraction) d).
 pose (s:=initial_child _ _ _ _ _ _ _ S l). pose(init:=total_capacity _ _ _ _ _ _ S).
 pose(done:=outputs _ _ _ _ _ _ _ _ _ _ _ _ _ s P).
 set(v:=choose[k;b;q;d;xs;ds;ys;es;dom;A;e]).
 apply(WalkSyntax.save _ _ _ _ _ _ _ _ _ _ ys es (unary CAbstraction e)).
 unfold WalkSyntax.point;apply and_intro;[|apply and_intro;[|apply and_intro]].
 - eapply BankBounds.lift;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,l|part 0 P].
 - eapply BankBounds.lift;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,l|part 1 P].
 - apply ArithmeticPairSquaring.unary_bound;part 2 P.
 - apply(write _ _ WalkProgram.abstraction v M);[|split;[component P|exact tt]|exact tt|apply eq_reflexivity].
   intro n;apply(Rows.field_at _ _ [k;b;q;d;xs;ds;ys;es;dom;A;e]);cbn [Rows.fits];repeat split;first[exact tt|in_fields init|in_fields done|apply fits_raw;in_fields sizes].
Qed.
Definition subj (app:bool) l r:=if app then binary TApp l r else l.
Definition rsubj (app:bool) (l r:term):=if app then r else l.
Definition tok (app:bool) dom q:=if app then q else pair_term q dom.
Definition fnq (app:bool) dom q:=if app then pair_term dom q else q.
Definition witness (app:bool) dom d r:=if app then pair_term dom (pair_term d r) else pair_term d r.
Lemma children_budget G app dom d r:derives G(Le(Succ(Add d r))(witness app dom d r)).
Proof. destruct app;[eapply transitive;[apply both|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]|apply both]. Qed.
Lemma right_lt G app dom d r:derives G(Le(Succ r)(witness app dom d r)).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticDigitBounds.extend_left|apply children_budget]. Qed.
Lemma left_lt G app dom d r:derives G(Le(Succ d)(witness app dom d r)).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionCancellation.extend_right|apply children_budget]. Qed.
Lemma join G z app k l r dom q d t i xs ds mid paid p ys es e (M:reserve G z)
 (S:derives G(start z i (witness app dom d t) xs ds))
 (R:derives G(WalkSyntax.point z false k (rsubj app l r) dom t i xs ds mid paid p))
 (L:derives G(WalkSyntax.point z true k l (fnq app dom q) d (Add i t) mid paid ys es e))
 (sizes:Rows.fits G(z 7)[k;l;r;dom;q;d;t]):
 derives G(result z app k (subj app l r)(tok app dom q)(witness app dom d t)i xs ds).
Proof. pose(lt:=children_budget G app dom d t).
 pose(sr:=initial_child _ _ _ _ _ _ _ S (right_lt G app dom d t)). pose(sl:=next_child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S R lt).
 pose(init:=total_capacity _ _ _ _ _ _ S). pose(pr:=outputs _ _ _ _ _ _ _ _ _ _ _ _ _ sr R).
 pose(pl:=outputs _ _ _ _ _ _ _ _ _ _ _ _ _ sl L). pose(sum:=sums G i d t _ lt).
 set(v:=choose[k;l;q;d;xs;ds;ys;es;dom;r;t;e;p;mid;paid]).
 assert(B:forall n,derives G(Le(v n)(small z))).
 { intro n;apply(Rows.field_at _ _ [k;l;q;d;xs;ds;ys;es;dom;r;t;e;p;mid;paid]);cbn [Rows.fits];repeat split;first [exact tt|in_fields init|in_fields pr|in_fields pl|apply fits_raw;in_fields sizes]. }
 apply(WalkSyntax.save _ _ _ _ _ _ _ _ _ _ ys es (witness app dom e p)).
 unfold WalkSyntax.point;apply and_intro;[|apply and_intro;[|apply and_intro]].
 - eapply BankBounds.lift;[exact sum|part 0 L].
 - eapply BankBounds.lift;[exact sum|part 1 L].
 - pose(bound:=ArithmeticPairSquaring.changed_tag G _ _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ L)))
    (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ R)))).
   destruct app;[apply ArithmeticPairSquaring.changed_tag;[apply ArithmeticPairSquaring.lower|exact bound]|exact bound].
 - destruct app;[apply(write _ _ WalkProgram.application v M B)|apply(write _ _ WalkProgram.cons_args v M B)].
   all:first[split;[component R|split;[component L|exact tt]]|exact tt|apply eq_reflexivity].
Qed.
Print Assumptions join.
