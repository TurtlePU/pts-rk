(** Primitive R costs of the comparison and equality witnesses used at a bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundProofRanks GroundProofCases GroundProofCostTree GroundProofCostCases
 GroundProofOrder GroundProofAtoms GroundProofBinders GroundProofLogic.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Lemma above_exact n G i b h : cost(above n G i b h) = 7+S b*7.
Proof. unfold above, neg;rewrite intro_cost.
 rewrite (below_exact _ _ _ _ _ _ _ _ _ (fun _=>3)) by (intros;reflexivity).
 rewrite constant_fees,length_seq,assume_cost;lia. Qed.
Lemma compare_exact n G i b : cost(compare_proof n G i b)=2.
Proof. unfold compare_proof. remove_cost_cast. reflexivity. Qed.
Lemma numeral_bound n G i b h : cost(below_numeral n G i b h)<=24+S i*7.
Proof. unfold below_numeral. eapply Nat.le_trans.
 - apply cases_bound with (f:=fun side=>if side:bool then 1 else 11+S i*7).
   intros [|] member;[reflexivity|]. destruct (Nat.eq_dec i b) as [eqv|neq].
   + destruct eqv;cbn [eq_rec_r eq_rec];change (1<=11+S i*7);lia.
   + unfold absurd;rewrite dne_cost. unfold neg;rewrite intro_cost.
     rewrite move_cost,mp_cost,assume_cost;price_rule (@above) (@above_exact);lia.
 - price_rule (@compare_proof) (@compare_exact). unfold fees. cbn [fees fold_right]. lia.
Qed.
Lemma transport_cost {n G} p F stable s t k e v :
 cost(@transport n G p F stable s t k e v)=1+cost e+cost v.
Proof. unfold transport;repeat remove_cost_cast;rewrite replace_cost;repeat remove_cost_cast;lia. Qed.
Lemma sym_cost {n G} s t k r e : cost(@sym n G s t k r e)=2+cost e.
Proof. unfold sym;price_rule (@transport) (@transport_cost);change (1+cost e+1=2+cost e);lia. Qed.
Lemma reindex_cost {n G} t x y k e p : cost(@reindex n G t x y k e p)=1+cost e+cost p.
Proof. unfold reindex;apply transport_cost. Qed.
Lemma under_cost {n G} A B k p : cost(@under n G A B k p)=cost p.
Proof. unfold under;apply move_cost. Qed.
Print Assumptions numeral_bound.
