(** Uniform bounds on the four actual bounded-quantifier proof constructors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundProofRanks GroundProofCostTree GroundProofCostCases
 GroundProofOrder GroundProofAtoms GroundProofBinders GroundProofLogic GroundProofCostArithmetic.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Lemma range_cost b N k same ev m G held :
 cost(range_num b N k same ev m G held) = 1+cost(ev(S m)G)+cost held.
Proof. unfold range_num;rewrite reindex_cost;remove_cost_cast;reflexivity. Qed.
Lemma number_cost b N l k room ev m G i h :
 cost(@number_below b N l k room ev m G i h) <= 27+cost(ev m G)+S i*7.
Proof. unfold number_below;rewrite reindex_cost,sym_cost,lift_cost.
 pose proof(numeral_bound m G i N h);lia. Qed.
Lemma both_cost {n G} A B k fee p q : cost(@both n G A B k fee p q)=1+cost p+cost q.
Proof. destruct p,q;reflexivity. Qed.
Lemma left_cost {n G} A B k fee p : cost(@GroundProofLogic.left n G A B k fee p)=1+cost p.
Proof. destruct p;reflexivity. Qed.
Lemma right_cost {n G} A B k fee p : cost(@GroundProofLogic.right n G A B k fee p)=1+cost p.
Proof. destruct p;reflexivity. Qed.
Lemma opposite_cost {n G} A k y no : cost(@opposite n G A k y no)=1+cost no+cost y.
Proof. destruct y,no;reflexivity. Qed.
Lemma neg_cost {n G} A k fee p : cost(@has_neg n G A k fee p)=1+cost p.
Proof. destruct p;reflexivity. Qed.

(* Expose only the imported ticket's proof constructor, leaving its derivation
   intact. The saved equality restores the cost of the same ticket. *)
Ltac open_ticket :=
 match goal with |- context[match ?pack with exist _ _ _ => _ end] =>
 let T := type of pack in
 lazymatch eval hnf in T with sig _ =>
 let d:=fresh "tree" in let h:=fresh "paid" in let E:=fresh "saved" in
 let p:=fresh "selected" in
 let f:=constr:(fun (p:T)=>cost p) in
 remember pack as p eqn:E;destruct p as [d h];apply (f_equal f) in E;
 change (nodes d=cost pack) in E; cbn [assume cost proj1_sig nodes];match goal with |- context[@nodes ?n ?G ?A d] => let lhs:=constr:(@nodes n G A d) in cost_equality lhs E end;clear E
 end end.

Theorem all_positive b F N l k stable same rank room ev m G every E C
 (eval_small:forall j J,cost(ev j J)<=E)
 (each:forall i h j J,cost(every i h j J)<=C):
 cost(all_yes b F N l k stable same rank room ev m G every)<=E+9+S N*(8+C).
Proof. unfold all_yes. open_ticket. rewrite intro_cost.
 eapply Nat.le_trans;[apply le_n_S,le_n_S,below_linear with (C:=4+C)|].
 - intros;price_rule (@transport) (@transport_cost);rewrite sym_cost,assume_cost.
   match goal with |- context[cost(every ?i ?h ?j ?J)] => specialize(each i h j J) end;lia.
 - rewrite range_cost,assume_cost. match goal with |- context[cost(ev ?j ?J)] => specialize(eval_small j J) end;lia.
Qed.
Print Assumptions all_positive.

Ltac use_bound fn th :=
 match goal with |- context[@cost ?n ?k ?G ?A ?p] =>
 let h := cost_instance fn th p in
 let e := fresh "upper" in pose proof h as e;
 lazymatch type of e with _ <= ?B => change (@cost n k G A p <= B) in e end
 end.
Ltac pay_eval ev H :=
 match goal with |- context[cost(ev ?j ?J)] => specialize(H j J)
 | h:context[cost(ev ?j ?J)] |- _ => specialize(H j J) end.

Theorem all_negative b F N l k stable rank room ev m G i hi bad E C
 (eval_small:forall j J,cost(ev j J)<=E) (one:forall J,cost(bad J)<=C):
 cost(all_no b F N l k stable rank room ev m G i hi bad)<=E+C+32+S i*7.
Proof. unfold all_no;price_rule (@has_neg) (@neg_cost);rewrite opposite_cost,mp_cost.
 repeat remove_cost_cast. price_rule (@inst) (@inst_cost);rewrite assume_cost.
 use_bound (@number_below) (@number_cost). pay_eval ev eval_small.
 match goal with |- context[cost(bad ?J)]=>specialize(one J) end;lia.
Qed.
Theorem some_positive b F N l k stable rank room ev m G i hi good E
 (eval_small:forall j J,cost(ev j J)<=E):
 cost(some_yes b F N l k stable rank room ev m G i hi good)<=E+cost good+29+S i*7.
Proof. unfold some_yes. open_ticket. repeat remove_cost_cast. rewrite both_cost.
 use_bound (@number_below) (@number_cost). pay_eval ev eval_small. lia.
Qed.
Theorem some_negative b F N l k stable same rank room ev m G bad E C
 (eval_small:forall j J,cost(ev j J)<=E)
 (each:forall i h j J,cost(bad i h j J)<=C):
 cost(some_no b F N l k stable same rank room ev m G bad)<=E+11+S N*(9+C).
Proof. unfold some_no;price_rule (@has_neg) (@neg_cost). open_ticket.
 eapply Nat.le_trans;[apply le_n_S,le_n_S,le_n_S,below_linear with (C:=5+C)|].
 - intros;rewrite opposite_cost;price_rule (@transport) (@transport_cost).
   rewrite assume_cost,under_cost,right_cost,assume_cost.
   match goal with |- context[cost(bad ?i ?h ?j ?J)]=>specialize(each i h j J) end;lia.
 - rewrite range_cost,left_cost,assume_cost;pay_eval ev eval_small;lia.
Qed.
Print Assumptions all_negative.
Print Assumptions some_positive.
Print Assumptions some_negative.
