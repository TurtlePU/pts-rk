(** The price is uniform in proof grade, number of ambient variables and context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundProofRanks GroundProofCases GroundProofLogic GroundProofOrder GroundProofAtoms
 GroundProofSubstitution GroundProofBinders GroundProofMatrix GroundProofCostTree GroundProofCostBinders
 GroundProofCostTerms GroundProofCostPolynomial.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Definition affordable {n p}(c:@compiler n p)(P:poly) :=
 forall v z, fits v z -> forall m G,cost(issue(projT2 c v)m G)<=run P z.
Lemma atomic {n} order (x y:term n):affordable(atom_compile order x y)(atom_price x y).
Proof. intros v z fit m G;destruct order;
 eapply Nat.le_trans;[exact(@atom_bound n m G true v x y)| |exact(@atom_bound n m G false v x y)|];
 unfold atom_price;cbn [run];pose proof(term_fits x v z fit);pose proof(term_fits y v z fit);lia.
Qed.
Lemma absurd_cost {n G} A k fee p : cost(@absurd n G A k fee p)=2+cost p.
Proof. unfold absurd;rewrite dne_cost;unfold neg;rewrite intro_cost,move_cost;reflexivity. Qed.
Ltac logical_cost := repeat first
 [price_rule (@has_neg) (@neg_cost) | price_rule (@absurd) (@absurd_cost)
 |price_rule (@both) (@both_cost) |price_rule (@opposite) (@opposite_cost)
 |price_rule (@GroundProofLogic.left) (@left_cost) |price_rule (@GroundProofLogic.right) (@right_cost)
 |price_rule (@under) (@GroundProofCostArithmetic.under_cost) |price_rule (@mp) (@mp_cost)
 |price_rule (@imp_intro) (@intro_cost) |price_rule (@assume) (@assume_cost)].
Lemma imp_bound {n G} A B a b k fees p q :
 cost(@implication_report n G A B a b k fees p q)<=6+cost p+cost q.
Proof. destruct a,b;unfold implication_report;cbn [signed] in *;logical_cost;lia. Qed.
Lemma and_bound {n G} A B a b k fees p q :
 cost(@and_report n G A B a b k fees p q)<=6+cost p+cost q.
Proof. destruct a,b;unfold and_report;cbn [signed] in *;logical_cost;lia. Qed.
Lemma compound_bound {n} (p q:formula n) a b L R flag (l:affordable a L)(r:affordable b R):
 affordable(compound p q a b flag)(compound_price L R).
Proof. destruct a as [kl a],b as [kr b]. intros v z fit m G.
 specialize(l v z fit m G);specialize(r v z fit m G);destruct flag;
 eapply Nat.le_trans;[apply imp_bound| |apply and_bound|];rewrite !lift_cost;
 unfold compound_price;cbn [run];cbn [projT2] in l,r. all:change(6+cost(issue(a v)m G)+cost(issue(b v)m G)<=6+(run L z+run R z));rewrite Nat.add_assoc;apply Nat.add_le_mono;[apply Nat.add_le_mono_l;exact l|exact r].
Qed.

Lemma quantifier_bound {n} (p:formula(S n))(t:term n) source P flag
 (child:affordable source P):affordable(quantifier p t source flag)(binder_price t P).
Proof.
 destruct source as [k provider]. intros v z fit m G.
 pose (N:=value v t). pose (C:=run P (z+run(term_price t)z)).
 assert (cap:N<=run(term_price t)z) by apply(term_fits _ _ _ fit).
 assert (children:forall i, i<=N -> forall j J,cost(issue(provider(add_digit v i))j J)<=C).
 { intros i small j J;apply(child _ (z+run(term_price t)z));apply extended;[exact fit|lia]. }
 destruct flag;unfold quantifier;cbn [projT2];
 match goal with |- context[scan ?f ?side ?stop] => destruct (scan f side stop) as [all|[i [small off]]] end;
 cbn [issue];repeat remove_cost_cast.
 all: eapply Nat.le_trans.
 - apply all_positive with (E:=eval_nodes t)(C:=C).
   + intros;price_rule (@evaluate) (@eval_exact);reflexivity.
   + intros;repeat remove_cost_cast;rewrite lift_cost;apply children;assumption.
 - unfold binder_price;cbn [run];rewrite substitution;cbn [run];fold N C;nia.
 - apply all_negative with (E:=eval_nodes t)(C:=C).
   + intros;price_rule (@evaluate) (@eval_exact);reflexivity.
   + intros;repeat remove_cost_cast;rewrite lift_cost;apply children;exact small.
 - unfold binder_price;cbn [run];rewrite substitution;cbn [run];fold N C;fold N in small;nia.
 - apply some_negative with (E:=eval_nodes t)(C:=C).
   + intros;price_rule (@evaluate) (@eval_exact);reflexivity.
   + intros;repeat remove_cost_cast;rewrite lift_cost;apply children;assumption.
 - unfold binder_price;cbn [run];rewrite substitution;cbn [run];fold N C;nia.
 - apply some_positive with (E:=eval_nodes t).
   intros;price_rule (@evaluate) (@eval_exact);reflexivity.
 - repeat remove_cost_cast;rewrite lift_cost. specialize(children i small m G).
   unfold binder_price;cbn [run];rewrite substitution;cbn [run];fold N C;fold N in small;nia.
Qed.

Fixpoint price {n p}(legal:@bounded n p):poly := match legal with
 | eq_ x y | le_ x y => atom_price x y
 | bot => constant 2
 | imp _ _ l r | and_ _ _ l r => compound_price(price l)(price r)
 | all_ t _ body | ex_ t _ body => binder_price t (price body) end.

Theorem compile_bound {n p}(legal:@bounded n p):affordable(compile p legal)(price legal).
Proof.
 induction legal as [n x y|n x y|n|n p q l ih r jh|n p q l ih r jh|n t p a ih|n t p a ih].
 - exact(atomic false x y).
 - exact(atomic true x y).
 - intros v z fit m G;reflexivity.
 - exact(compound_bound p q _ _ _ _ true ih jh).
 - exact(compound_bound p q _ _ _ _ false ih jh).
 - exact(quantifier_bound p t _ _ true ih).
 - exact(quantifier_bound p t _ _ false ih).
Qed.
Print Assumptions compile_bound.
