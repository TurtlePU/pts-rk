(** The graph's physical constructors, including the single emitting leaf. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkRules.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticPairDeductions ArithmeticPairSquaring
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticDigitBounds ArithmeticArgumentPruning ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Local Abbreviation small z:=(ArithmeticTermTowerBounds.iterate 500 (cap z)).
Local Abbreviation nilc:=(atom GEmpty).
Lemma old_field G z op fields j (M:reserve G z)(O:derives G(source z op fields)):
 derives G(Le(nth j fields Zero)(z 7)).
Proof. eapply transitive;[exact(Rows.within _ _ _ _ _ j O)|component M]. Qed.
Lemma original_field G z op fields j (M:reserve G z)(O:derives G(raw z op fields)):
 derives G(Le(nth j fields Zero)(z 7)).
Proof. eapply transitive;[exact(Rows.within _ _ _ _ _ j O)|component M]. Qed.
Lemma both G p q : derives G(Le(Succ(Add p q))(pair_term p q)).
Proof. unfold pair_term;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 eapply transitive;[|apply ArithmeticPairDeductions.tag_margin].
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticPairDeductions.square_lower. Qed.
Lemma sums G i l r d (L:derives G(Le(Succ(Add l r))d)):
 derives G(Le(Add(Add i r)l)(Add i d)).
Proof. eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 apply ArithmeticAdditionOrder.right_monotone;eapply left_equality;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticCallBounds.forget_successor,L]. Qed.
Lemma initial_child G z i d j xs ds (S:derives G(start z i d xs ds))(L:derives G(Le(Succ j)d)):
 derives G(start z i j xs ds).
Proof. apply and_intro;[|exact(and_right _ _ _ S)];eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,L|part 0 S]. Qed.
Lemma next_child G z tag k b q r i xs ds mid paid e l d
 (S:derives G(start z i d xs ds))(P:derives G(WalkSyntax.point z tag k b q r i xs ds mid paid e))
 (L:derives G(Le(Succ(Add l r))d)):derives G(start z (Add i r) l mid paid).
Proof. apply and_intro;[eapply transitive;[apply sums,L|part 0 S]|apply and_intro;[part 0 P|part 1 P]]. Qed.
Lemma no_write G z tag k b q d i xs ds (S:derives G(start z i d xs ds))
 (H:derives G(graph z tag k b q d xs ds xs ds d)):derives G(result z tag k b q d i xs ds).
Proof. apply (WalkSyntax.save _ _ _ _ _ _ _ _ _ _ xs ds d);unfold WalkSyntax.point;apply and_intro;[|apply and_intro;[|apply and_intro]].
 all:first [eapply BankBounds.lift;[apply ArithmeticAdditionCancellation.extend_right|first[part 1 S|component S]]|
 apply ArithmeticPairSquaring.lower|exact H].
Qed.
Definition leaf_tag op :=match op with WalkProgram.sort=>TSort|_=>TVar end.
Lemma literal G z op k c q d i xs ds j (M:reserve G z)(S:derives G(start z i d xs ds))
 (selects:In op [WalkProgram.sort;below;above])
 (sizes:Rows.fits G (z 7)[k;c;q;d;j])
 (letv:=choose [k;c;q;d;xs;ds;Zero;Zero;j])
 (D:facts G(z 4)(z 2)(original op letv)) (T:derives G(condition op letv)):
 derives G(result z true k (unary(leaf_tag op)c) q d i xs ds).
Proof. pose (room:=total_capacity _ _ _ _ _ _ S).
 assert(B:forall n,derives G(Le(letv n)(small z))).
 { intro n;apply (Rows.field_at _ _ [k;c;q;d;xs;ds;Zero;Zero;j]);cbn [Rows.fits];repeat split;first [exact tt|apply zero|
 exact(Rows.field_at _ _ _ 1 room)|exact(Rows.field_at _ _ _ 2 room)|apply fits_raw;
 first[exact(Rows.field_at _ _ _ 0 sizes)|exact(Rows.field_at _ _ _ 1 sizes)|exact(Rows.field_at _ _ _ 2 sizes)|
 exact(Rows.field_at _ _ _ 3 sizes)|exact(Rows.field_at _ _ _ 4 sizes)]]. }
 destruct op;try solve [exfalso;cbn [In] in selects;intuition discriminate].
 all:eapply no_write;[exact S|lazymatch type of D with facts _ _ _ (original ?op _) => exact(write _ _ op _ M B tt D T) end].
Qed.
Lemma emit G z k c q d i xs ds (M:reserve G z)(S:derives G(start z i d xs ds))
 (sizes:Rows.fits G(z 7)[k;c;q;d])(N:derives G(raw z Natural[c;k]))
 (positive:derives G(Le(Succ Zero)d))(bound:derives G(Le(atom CVar)(sq d))):
 derives G(result z true k (unary TVar c) q d i xs ds).
Proof. pose (room:=total_capacity _ _ _ _ _ _ S). set(v:=choose [k;c;q;d;xs;ds]).
 assert(B:forall n,derives G(Le(v n)(small z))).
 { intro n;apply(Rows.field_at _ _ [k;c;q;d;xs;ds]);cbn [Rows.fits];repeat split;first [exact tt|
 exact(Rows.field_at _ _ _ 1 room)|exact(Rows.field_at _ _ _ 2 room)|apply fits_raw;
 first[exact(Rows.field_at _ _ _ 0 sizes)|exact(Rows.field_at _ _ _ 1 sizes)|exact(Rows.field_at _ _ _ 2 sizes)|exact(Rows.field_at _ _ _ 3 sizes)]]. }
 assert(L:derives G(Le(Succ i)(Add i d))).
 { eapply left_equality;[apply ArithmeticEquality.transitivity with (t:=Succ(Add i Zero));[apply arithmetic,addition_successor|apply successor,arithmetic,addition_zero]|].
   apply ArithmeticAdditionOrder.right_monotone,positive. }
 apply(WalkSyntax.save _ _ _ _ _ _ _ _ _ _ (pair_term q xs)(pair_term d ds)(atom CVar)).
 unfold WalkSyntax.point;apply and_intro;[|apply and_intro;[|apply and_intro;[exact bound|]]].
 - eapply BankBounds.lift;[exact L|apply BankBounds.pair_step;[apply BankBounds.small_input;exact(Rows.field_at _ _ _ 2 sizes)|part 1 S]].
 - eapply BankBounds.lift;[exact L|apply BankBounds.pair_step;[apply BankBounds.small_input;exact(Rows.field_at _ _ _ 3 sizes)|component S]].
 - exact(write _ _ selected v M B tt (N,tt) (eq_reflexivity _ _)).
Qed.
Lemma empty G z k b i xs ds (M:reserve G z)(S:derives G(start z i nilc xs ds))
 (K:derives G(Le k(z 7)))(B:derives G(Le b(z 7))):derives G(result z false k b nilc nilc i xs ds).
Proof. pose(room:=total_capacity _ _ _ _ _ _ S);set(v:=choose[k;b;Zero;Zero;xs;ds]).
 apply no_write;[exact S|]. apply(write _ _ WalkProgram.nil_args v M);[|exact tt|exact tt|apply eq_reflexivity].
 intro n;apply(Rows.field_at _ _ [k;b;Zero;Zero;xs;ds]);cbn [Rows.fits];repeat split;first [exact tt|apply zero|
 apply fits_raw;assumption|exact(Rows.field_at _ _ _ 1 room)|exact(Rows.field_at _ _ _ 2 room)].
Qed.
