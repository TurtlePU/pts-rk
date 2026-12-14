From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundProofRanks GroundProofSubstitution GroundProofOrder GroundProofAtoms
 GroundProofCostTree GroundProofCostArithmetic GroundProofCostBinders.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Fixpoint eval_nodes {n} (t:term n) := match t with
 | variable _ | zero => 1
 | successor s => 2+eval_nodes s
 | addition x y | multiplication x y => 7+eval_nodes x+eval_nodes y end.
Lemma congr_cost {n G} f s t k room e :
 cost(@congr n G f s t k room e)=2+cost e.
Proof. unfold congr;price_rule (@transport) (@transport_cost);change(1+cost e+1=2+cost e);lia. Qed.
Lemma trans_cost {n G} s t u k a b : cost(@trans n G s t u k a b)=1+cost b+cost a.
Proof. unfold trans;apply transport_cost. Qed.
Lemma binary_cost {n G} f x y i j k room p q :
 cost(@binary n G f x y i j k room p q)=7+cost p+cost q.
Proof. destruct f;unfold binary;
 repeat price_rule (@trans) (@trans_cost);repeat remove_cost_cast;
 repeat price_rule (@congr) (@congr_cost);rewrite scheme_cost;lia. Qed.
Lemma eval_exact {a n} v (t:term a) G k room :
 cost(@evaluate a n v t G k room)=eval_nodes t.
Proof. induction t;[reflexivity|reflexivity| | |];
 unfold evaluate at 1;cbn [term_rec term_rect eval_nodes];
 first [price_rule (@congr) (@congr_cost)|price_rule (@binary) (@binary_cost)];
 repeat match goal with H : cost ?p = _ |- _ => fold p;rewrite H end;lia.
Qed.
Lemma numeric_atom n G order i j :
 cost(at_numerals n G order i j)<=31+7*(i+j).
Proof.
 destruct order;unfold at_numerals,verdict;
 [generalize (Nat.leb_le i j) (Nat.leb_gt i j);destruct(i<=?j) |generalize (Nat.eqb_eq i j) (Nat.eqb_neq i j);destruct(i=?j)];intros.
 - use_bound (@below_numeral) (@numeral_bound);lia.
 - price_rule (@above) (@above_exact);lia.
 - repeat remove_cost_cast;reflexivity || (change (1<=31+7*(i+j));lia).
 - change (1<=31+7*(i+j));lia.
Qed.
Lemma atom_bound {a n} G order v (x y:term a):
 cost(@decide a n G order v x y)<=37+eval_nodes x+eval_nodes y+7*(value v x+value v y).
Proof. unfold decide;repeat price_rule (@transport) (@transport_cost);
 repeat price_rule (@sym) (@sym_cost);repeat price_rule (@evaluate) (@eval_exact).
 use_bound (@at_numerals) (@numeric_atom);lia.
Qed.
Print Assumptions eval_exact.
Print Assumptions atom_bound.
