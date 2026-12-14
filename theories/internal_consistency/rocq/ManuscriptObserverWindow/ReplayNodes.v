(** Replay the compound observer rules while charging newly constructed
    environments and arrow tokens to a strict descent of the old witness. *)
From Stdlib Require Import List Lia.
From ManuscriptObserverWindow Require Export WindowPrices.
From ObserverExpansion Require Import BankBounds.
From ManuscriptObservationCost Require Views.
From PTSrk.FiniteObservations Require ObservationProgram.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticArgumentPruning ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation row V H:=(fact H(Succ V)).
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation nilc:=(atom GEmpty).
(* Each rule local is a field or a subterm of a field of the written head. *)
Ltac subterm G x y:=
 first [unify x y;apply reflexive|
 lazymatch y with
 |binary ?tag ?a ?b=>first [eapply transitive with(t:=a);[subterm G x a|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]|
   eapply transitive with(t:=b);[subterm G x b|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound]]
 |unary ?tag ?a=>eapply transitive with(t:=a);[subterm G x a|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]
 |pair_term ?a ?b=>first [eapply transitive with(t:=a);[subterm G x a|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]|
   eapply transitive with(t:=b);[subterm G x b|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]]
 end].
Ltac find_field G x xs P:=
 lazymatch xs with ?a::?rest=> first [eapply lower with(y:=a);[subterm G x a|exact(and_left _ _ _ P)]|
 let t:=constr:(and_right _ _ _ P) in find_field G x rest t] end.
Ltac field_price P:=lazymatch type of P with derives ?G (permit ?B ?i ?d ?xs)=>
 lazymatch goal with |-derives _ (budget _ _ ?x)=>let p:=constr:(and_right _ _ _ P) in find_field G x xs p end end.
Ltac fields_fit P := cbn [Rows.fits];repeat split;first[exact tt|eapply WindowPrices.fit;[exact(and_left _ _ _ P)|field_price P]].
Ltac child_prices P:=apply and_intro;[eapply descend;[exact(and_left _ _ _ P)|first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound|
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound];first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]]]|];
 unfold points;cbn[fold_right];repeat first [apply and_intro|apply eq_reflexivity|solve[apply raise;field_price P]|
 solve[apply frame;field_price P]|solve[apply pair_step;field_price P]].
Ltac model_of M:=exact(and_left _ _ _ (and_right _ _ _ M)).
Ltac room_of M:=exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))).
Lemma lam G e i a E A b xs q d (M:derives G(tab e))
 (P:derives G(permit(e 6)i (unary CAbstraction d)[a;E;binary TLam A b;pair_term xs q;unary CAbstraction d]))
 (child:derives G(branch true e [a;cell E xs;b;q;d] d)):
 derives G(row(e 4)(e 5) Tree[a;E;binary TLam A b;pair_term xs q;unary CAbstraction d]).
Proof. eapply Rows.abstraction;[model_of M|room_of M|fields_fit P|].
 eapply (read _ true _ _ _ _ _ _ (Succ i));[exact child|child_prices P].
Qed.
Lemma app G e i a E f u q xs df ds (M:derives G(tab e))
 (P:derives G(permit(e 6)i (pair_term xs(pair_term df ds))[a;E;binary TApp f u;q;pair_term xs(pair_term df ds)]))
 (dom:derives G(row(e 4)(e 5) Context[xs]))
 (head:derives G(branch true e [a;E;f;pair_term xs q;df]df))
 (tail:derives G(branch false e [a;E;u;xs;ds]ds)):
 derives G(row(e 4)(e 5) Tree[a;E;binary TApp f u;q;pair_term xs(pair_term df ds)]).
Proof. eapply Rows.application;[model_of M|room_of M|fields_fit P|exact dom| |].
 - eapply (read _ true _ _ _ _ _ _ (Succ i));[exact head|child_prices P].
 - eapply (read _ false _ _ _ _ _ _ (Succ i));[exact tail|child_prices P].
Qed.
Lemma cons G e i a E u q xs d ds (M:derives G(tab e))
 (P:derives G(permit(e 6)i(pair_term d ds)[a;E;u;pair_term q xs;pair_term d ds]))
 (head:derives G(branch true e [a;E;u;q;d]d))(tail:derives G(branch false e [a;E;u;xs;ds]ds)):
 derives G(row(e 4)(e 5) Children[a;E;u;pair_term q xs;pair_term d ds]).
Proof. eapply Rows.cons_args;[model_of M|room_of M|fields_fit P| |].
 - eapply (read _ true _ _ _ _ _ _ (Succ i));[exact head|child_prices P].
 - eapply (read _ false _ _ _ _ _ _ (Succ i));[exact tail|child_prices P].
Qed.
