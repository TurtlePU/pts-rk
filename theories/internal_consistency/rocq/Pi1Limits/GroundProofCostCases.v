(** The actual continuation fold consumes each occurrence once, in list order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundProofRanks GroundProofCases GroundProofCostTree.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Definition fees {X} (f:X->nat) xs := fold_right (fun x z => 4 + f x + z) 0 xs.

Lemma fold_bound {X n} G (B:formula n) (F:X->formula n) k room xs paid head branches f
 (bound:forall i hi, cost(branches i hi)<=f i) :
 cost(fold_map G B F k room xs paid head branches) <= cost head + fees f xs.
Proof.
 revert paid head branches bound. induction xs as [|i xs ih];intros.
 - change (cost head <= cost head + 0);lia.
 - cbn [fold_map]. eapply Nat.le_trans;[apply ih;intros;apply bound|].
   count_rules. try rewrite (@intro_cost n (neg B::G) (F i) falsity k). count_rules.
   change (S(cost head+S(S(1+cost(branches i (or_introl eq_refl)))))+fees f xs  <= cost head+(4+f i+fees f xs)).
   specialize(bound i (or_introl eq_refl));lia.
Qed.
Lemma fold_exact {X n} G (B:formula n) (F:X->formula n) k room xs paid head branches f
 (price:forall i hi, cost(branches i hi)=f i) :
 cost(fold_map G B F k room xs paid head branches) = cost head + fees f xs.
Proof.
 revert paid head branches price. induction xs as [|i xs ih];intros.
 - change (cost head = cost head + 0);lia.
 - cbn [fold_map]. etransitivity;[apply ih;intros;apply price|].
   count_rules. try rewrite (@intro_cost n (neg B::G) (F i) falsity k). count_rules.
   change (S(cost head+S(S(1+cost(branches i (or_introl eq_refl)))))+fees f xs = cost head+(4+f i+fees f xs)).
   rewrite price;lia.
Qed.
Lemma cases_bound {X n} G (B:formula n) (F:X->formula n) k xs room paid options branches f
 (bound:forall i hi,cost(branches i hi)<=f i) :
 cost(cases G B F k xs room paid options branches)<=cost options + 2 + fees f xs.
Proof. unfold cases;count_rules;try rewrite (@intro_cost n G (neg B) falsity k).
 eapply Nat.le_trans;[apply le_n_S,le_n_S,fold_bound;exact bound|]. count_rules;lia. Qed.
Lemma cases_exact {X n} G (B:formula n) (F:X->formula n) k xs room paid options branches f
 (price:forall i hi,cost(branches i hi)=f i) :
 cost(cases G B F k xs room paid options branches)=cost options + 2 + fees f xs.
Proof. unfold cases;count_rules;try rewrite (@intro_cost n G (neg B) falsity k);rewrite (fold_exact _ _ _ _ _ _ _ _ _ f price);count_rules;lia. Qed.
Lemma r4_cost {n} G bound (t:term n) k room : cost(r4 G bound t k room)=2.
Proof. unfold r4. rewrite (@rec_cost _ n G k (implication (less_equal t (numeral bound)))). rewrite (@rec_cost _ n G k (fun x=>implication (less_equal t x) _)). reflexivity. Qed.
Lemma below_bound {n} G (B:formula n) t b k room answer inside branches f
 (bound:forall i hi,cost(branches i hi)<=f i):
 cost(below G B t b k room answer inside branches)<=cost inside+5+fees f(seq 0(S b)).
Proof. unfold below. eapply Nat.le_trans;[apply cases_bound with (f:=f);intros;apply bound|].
 count_rules;rewrite r4_cost;lia. Qed.
Lemma below_exact {n} G (B:formula n) t b k room answer inside branches f
 (price:forall i hi,cost(branches i hi)=f i):
 cost(below G B t b k room answer inside branches)=cost inside+5+fees f(seq 0(S b)).
Proof. unfold below;rewrite (cases_exact _ _ _ _ _ _ _ _ _ f) by (intros;apply price).
 count_rules;rewrite r4_cost;lia. Qed.
Lemma constant_fees {X} C (xs:list X) : fees (fun _=>C) xs = length xs*(4+C).
Proof. unfold fees;induction xs;cbn [fold_right length Nat.mul];lia. Qed.
Theorem below_linear {n} G (B:formula n) t b k room answer inside branches C
 (all_small:forall i hi,cost(branches i hi)<=C):
 cost(below G B t b k room answer inside branches)<=cost inside+5+(S b)*(4+C).
Proof. eapply Nat.le_trans;[exact(below_bound _ _ _ _ _ _ _ _ _ (fun _=>C) all_small)|].
 rewrite constant_fees,length_seq;reflexivity. Qed.
Print Assumptions below_exact.
Print Assumptions below_linear.
