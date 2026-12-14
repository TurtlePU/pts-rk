(** Domain-explicit predicate semantics for the SUM templates. The same
    witness formulas apply to the total EA relational model and to the H
    natural-ordinal subtype with its partial operation graphs. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Theories EARelationalSemantics SumInterpretation
  SumArithmeticLaws SumAtomicArithmetic SumFiniteArithmetic.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition sum_classical := forall P : Prop, ~ ~ P -> P.
Definition sum_rel_term M (rho : er_valuation M) t :=
  match t with Var i => rho i | _ => er_default M end.
Fixpoint sum_rel_denote M (D : er_carrier M -> Prop) rho p : Prop :=
  match p with
  | Eq a b => er_equality M (sum_rel_term M rho a) (sum_rel_term M rho b)
  | Rel1 _ a => er_zero M (sum_rel_term M rho a)
  | Rel2 r a b => match r with
      | 0 => er_order M (sum_rel_term M rho a) (sum_rel_term M rho b)
      | 1 => er_successor M (sum_rel_term M rho a) (sum_rel_term M rho b)
      | _ => er_exponent M (sum_rel_term M rho a) (sum_rel_term M rho b) end
  | Rel3 r a b c => er_binary M r (sum_rel_term M rho a) (sum_rel_term M rho b) (sum_rel_term M rho c)
  | Imp p q => sum_rel_denote M D rho p -> sum_rel_denote M D rho q
  | Not p => ~ sum_rel_denote M D rho p
  | All p => forall x, D x -> sum_rel_denote M D (er_extend M x rho) p
  end.

Lemma sum_rel_term_ren M rho f t : sum_rel_term M rho (ren_term f t) =
  sum_rel_term M (fun i => rho (f i)) t.
Proof. destruct t; reflexivity. Qed.
Lemma sum_rel_term_ext M rho tau t : (forall i, rho i = tau i) ->
  sum_rel_term M rho t = sum_rel_term M tau t.
Proof. intro E. destruct t; cbn [sum_rel_term]; auto. Qed.
Lemma sum_rel_term_lift M rho x t :
  sum_rel_term M (er_extend M x rho) (ren_term S t) = sum_rel_term M rho t.
Proof. rewrite sum_rel_term_ren. reflexivity. Qed.

Lemma sum_rel_and M (classic : sum_classical) D rho p q :
  sum_rel_denote M D rho (And p q) <-> sum_rel_denote M D rho p /\ sum_rel_denote M D rho q.
Proof. cbn [And sum_rel_denote]. split; [intro H; split; apply classic; tauto|tauto]. Qed.
Lemma sum_rel_or M (classic : sum_classical) D rho p q :
  sum_rel_denote M D rho (Or p q) <-> sum_rel_denote M D rho p \/ sum_rel_denote M D rho q.
Proof. cbn [Or sum_rel_denote]. split; [intro H; apply classic; tauto|tauto]. Qed.
Lemma sum_rel_zero M D rho a : sum_rel_denote M D rho (sum_zero_atom a) <-> er_zero M (sum_rel_term M rho a).
Proof. reflexivity. Qed.
Lemma sum_rel_order M (classic : sum_classical) D rho a b : sum_rel_denote M D rho (sum_order_atom a b) <->
  er_order M (sum_rel_term M rho a) (sum_rel_term M rho b).
Proof. reflexivity. Qed.
Lemma sum_rel_successor M (classic : sum_classical) D rho a b : sum_rel_denote M D rho (sum_successor_atom a b) <->
  er_successor M (sum_rel_term M rho a) (sum_rel_term M rho b).
Proof. reflexivity. Qed.
Lemma sum_rel_addition M D rho a b c : sum_rel_denote M D rho (sum_addition_atom a b c) <->
  er_addition M (sum_rel_term M rho a) (sum_rel_term M rho b) (sum_rel_term M rho c).
Proof. reflexivity. Qed.
Lemma sum_rel_multiplication M D rho a b c : sum_rel_denote M D rho (sum_multiplication_atom a b c) <->
  er_multiplication M (sum_rel_term M rho a) (sum_rel_term M rho b) (sum_rel_term M rho c).
Proof. reflexivity. Qed.
Lemma sum_rel_exponent M D rho a b : sum_rel_denote M D rho (sum_exponent_atom a b) <->
  er_exponent M (sum_rel_term M rho a) (sum_rel_term M rho b).
Proof. reflexivity. Qed.
Lemma sum_rel_exists M (classic : sum_classical) D rho b p :
  sum_rel_denote M D rho (sum_exists b p) <->
  exists x, D x /\ er_order M x (sum_rel_term M rho b) /\ sum_rel_denote M D (er_extend M x rho) p.
Proof.
  unfold sum_exists. cbn [sum_rel_denote].
  setoid_rewrite (sum_rel_order M classic). setoid_rewrite sum_rel_term_lift.
  cbn [sum_rel_term er_extend]. split.
  - intro H. apply classic. intro Hno. apply H. intros x Hx Hle Hp. apply Hno. exists x. auto.
  - intros [x [Hx [Hle Hp]]] H. exact (H x Hx Hle Hp).
Qed.
Lemma sum_rel_lift_two M rho u v t :
  sum_rel_term M (er_extend M v (er_extend M u rho)) (sum_lift_term 2 t) = sum_rel_term M rho t.
Proof. unfold sum_lift_term. rewrite sum_rel_term_ren. reflexivity. Qed.
Lemma sum_rel_lift_three M rho u v w t :
  sum_rel_term M (er_extend M w (er_extend M v (er_extend M u rho))) (sum_lift_term 3 t) = sum_rel_term M rho t.
Proof. unfold sum_lift_term. rewrite sum_rel_term_ren. reflexivity. Qed.
Local Opaque sum_rel_denote.

Theorem sum_rel_equality_formula_denote M (classic : sum_classical) D rho a b c d :
  sum_rel_denote M D rho (sum_equality_formula a b c d) <->
  sum_pair_equality M D (sum_rel_term M rho a) (sum_rel_term M rho b)
    (sum_rel_term M rho c) (sum_rel_term M rho d).
Proof.
  unfold sum_equality_formula, sum_pair_equality. rewrite (sum_rel_or M classic).
  repeat rewrite (sum_rel_exists M classic).
  repeat setoid_rewrite (sum_rel_and M classic).
  setoid_rewrite sum_rel_addition. setoid_rewrite sum_rel_term_lift.
  cbn [sum_rel_term er_extend]. reflexivity.
Qed.

Theorem sum_rel_order_formula_denote M (classic : sum_classical) D rho a b c d :
  sum_rel_denote M D rho (sum_order_formula a b c d) <->
  sum_pair_order M D (sum_rel_term M rho a) (sum_rel_term M rho b)
    (sum_rel_term M rho c) (sum_rel_term M rho d).
Proof.
  unfold sum_order_formula, sum_pair_order.
  rewrite (sum_rel_exists M classic). setoid_rewrite (sum_rel_exists M classic).
  setoid_rewrite (sum_rel_equality_formula_denote M classic).
  setoid_rewrite sum_rel_term_lift. setoid_rewrite sum_rel_lift_two.
  cbn [sum_rel_term er_extend]. reflexivity.
Qed.

Theorem sum_rel_successor_branch_denote M (classic : sum_classical) D rho a b c d :
  sum_rel_denote M D rho (sum_successor_branch a b c d) <->
  sum_pair_successor_branch M D (sum_rel_term M rho a) (sum_rel_term M rho b)
    (sum_rel_term M rho c) (sum_rel_term M rho d).
Proof.
  unfold sum_successor_branch, sum_pair_successor_branch.
  rewrite (sum_rel_exists M classic). setoid_rewrite (sum_rel_exists M classic).
  repeat setoid_rewrite (sum_rel_and M classic). setoid_rewrite (sum_rel_successor M classic).
  setoid_rewrite sum_rel_addition. setoid_rewrite sum_rel_term_lift.
  setoid_rewrite sum_rel_lift_two. cbn [sum_rel_term er_extend]. reflexivity.
Qed.

Theorem sum_rel_successor_formula_denote M (classic : sum_classical) D rho a b c d :
  sum_rel_denote M D rho (sum_successor_formula a b c d) <->
  sum_pair_successor M D (sum_rel_term M rho a) (sum_rel_term M rho b)
    (sum_rel_term M rho c) (sum_rel_term M rho d).
Proof.
  unfold sum_successor_formula, sum_pair_successor.
  rewrite (sum_rel_or M classic). repeat rewrite (sum_rel_successor_branch_denote M classic).
  reflexivity.
Qed.

Theorem sum_rel_one_formula_denote M (classic : sum_classical) D rho a :
  sum_rel_denote M D rho (sum_one_formula a) <->
  sum_pair_one M D (sum_rel_term M rho a).
Proof.
  unfold sum_one_formula, sum_pair_one. rewrite (sum_rel_exists M classic).
  repeat setoid_rewrite (sum_rel_and M classic). setoid_rewrite sum_rel_zero.
  setoid_rewrite (sum_rel_successor M classic). setoid_rewrite sum_rel_term_lift.
  cbn [sum_rel_term er_extend]. reflexivity.
Qed.

Theorem sum_rel_exponent_branch_denote M (classic : sum_classical) D rho a b c d bound :
  sum_rel_denote M D rho (sum_exponent_branch a b c d bound) <->
  sum_pair_exp_branch M D (sum_rel_term M rho a) (sum_rel_term M rho b)
    (sum_rel_term M rho c) (sum_rel_term M rho d) (sum_rel_term M rho bound).
Proof.
  unfold sum_exponent_branch, sum_pair_exp_branch.
  repeat first [setoid_rewrite (sum_rel_exists M classic) | setoid_rewrite (sum_rel_and M classic)].
  setoid_rewrite sum_rel_addition. setoid_rewrite (sum_rel_successor M classic).
  setoid_rewrite sum_rel_exponent. setoid_rewrite (sum_rel_equality_formula_denote M classic).
  setoid_rewrite sum_rel_term_lift. setoid_rewrite sum_rel_lift_two.
  setoid_rewrite sum_rel_lift_three. cbn [sum_rel_term er_extend]. reflexivity.
Qed.

Theorem sum_rel_exponent_formula_denote M (classic : sum_classical) D rho a b c d :
  sum_rel_denote M D rho (sum_exponent_formula a b c d) <->
  sum_pair_exponent M D (sum_rel_term M rho a) (sum_rel_term M rho b)
    (sum_rel_term M rho c) (sum_rel_term M rho d).
Proof.
  unfold sum_exponent_formula, sum_pair_exponent.
  repeat rewrite (sum_rel_or M classic). repeat rewrite (sum_rel_and M classic).
  repeat rewrite (sum_rel_or M classic). repeat rewrite (sum_rel_and M classic).
  repeat rewrite sum_rel_zero. repeat rewrite (sum_rel_one_formula_denote M classic).
  repeat rewrite (sum_rel_order M classic). repeat rewrite (sum_rel_exponent_branch_denote M classic).
  cbn [sum_rel_denote].
  rewrite (sum_rel_and M classic). repeat rewrite sum_rel_zero. reflexivity.
Qed.

Fixpoint sum_rel_many M D (bounds : list (er_carrier M)) rho p : Prop :=
  match bounds with
  | [] => sum_rel_denote M D rho p
  | b :: rest => exists x, D x /\ er_order M x b /\ sum_rel_many M D rest (er_extend M x rho) p
  end.

Theorem sum_rel_exists_many_at_denote M (classic : sum_classical) D bounds p k rho tau :
  (forall i, tau (k+i) = rho i) ->
  (sum_rel_denote M D tau (sum_exists_many_at k bounds p) <->
    sum_rel_many M D (map (sum_rel_term M rho) bounds) tau p).
Proof.
  revert k rho tau. induction bounds as [|b rest IH]; intros k rho tau E;
    cbn [sum_exists_many_at sum_rel_many map]; [reflexivity|].
  rewrite (sum_rel_exists M classic).
  assert (Et : sum_rel_term M tau (sum_lift_term k b) = sum_rel_term M rho b).
  { unfold sum_lift_term. rewrite sum_rel_term_ren. apply sum_rel_term_ext. exact E. }
  rewrite Et. split; intros [x [HD [Hle Hrest]]]; exists x; repeat split; try assumption.
  - apply (proj1 (IH (S k) rho (er_extend M x tau) ltac:(intro i; cbn [Nat.add er_extend]; apply E))). exact Hrest.
  - apply (proj2 (IH (S k) rho (er_extend M x tau) ltac:(intro i; cbn [Nat.add er_extend]; apply E))). exact Hrest.
Qed.

Theorem sum_rel_exists_many_denote M (classic : sum_classical) D bounds p rho :
  sum_rel_denote M D rho (sum_exists_many bounds p) <->
  sum_rel_many M D (map (sum_rel_term M rho) bounds) rho p.
Proof. apply (sum_rel_exists_many_at_denote M classic D bounds p 0 rho rho). reflexivity. Qed.

Theorem sum_rel_conjunction_denote M (classic : sum_classical) (HM : sum_basic_laws M) D rho ps :
  sum_rel_denote M D rho (sum_conjunction ps) <->
  Forall (sum_rel_denote M D rho) ps.
Proof.
  induction ps as [|p rest IH]; cbn [sum_conjunction].
  - change (er_equality M (rho 0) (rho 0) <->
      Forall (sum_rel_denote M D rho) []).
    split; [constructor|intros _; apply sum_eq_refl, HM].
  - rewrite (sum_rel_and M classic), IH. split.
    + intros [Hp Hrest]. constructor; assumption.
    + intros H. inversion H; auto.
Qed.

Lemma sum_rel_block_ext M D k xs ys out : (forall i, xs i = ys i) ->
  (sum_bounded_tree M D k xs out <-> sum_bounded_tree M D k ys out).
Proof.
  revert xs ys out. induction k as [|k IH]; intros xs ys out E; cbn [sum_bounded_tree].
  - now rewrite E.
  - split; intros [r [Hr [Hro [s [Hs [Hso [Hadd [Hleft Hright]]]]]]]];
      exists r; repeat split; try assumption; exists s; repeat split; try assumption.
    + exact (proj1 (IH xs ys r E) Hleft).
    + exact (proj1 (IH (fun i => xs (2^k+i)) (fun i => ys (2^k+i)) s (fun i => E (2^k+i))) Hright).
    + exact (proj2 (IH xs ys r E) Hleft).
    + exact (proj2 (IH (fun i => xs (2^k+i)) (fun i => ys (2^k+i)) s (fun i => E (2^k+i))) Hright).
Qed.

Lemma sum_rel_block_lift_two M D k rho u v xs out :
  sum_bounded_tree M D k
    (fun i => sum_rel_term M (er_extend M v (er_extend M u rho)) (sum_lift_term 2 (xs i))) out <->
  sum_bounded_tree M D k (fun i => sum_rel_term M rho (xs i)) out.
Proof. apply sum_rel_block_ext. intro i. apply sum_rel_lift_two. Qed.

Theorem sum_rel_block_denote M (classic : sum_classical) D k xs out rho :
  sum_rel_denote M D rho (sum_block k xs out) <->
  sum_bounded_tree M D k (fun i => sum_rel_term M rho (xs i)) (sum_rel_term M rho out).
Proof.
  revert xs out rho. induction k as [|k IH]; intros xs out rho; cbn [sum_block sum_bounded_tree].
  - reflexivity.
  - rewrite (sum_rel_exists M classic). setoid_rewrite (sum_rel_exists M classic).
    repeat setoid_rewrite (sum_rel_and M classic). setoid_rewrite sum_rel_addition.
    setoid_rewrite IH. setoid_rewrite sum_rel_block_lift_two.
    setoid_rewrite sum_rel_term_lift. setoid_rewrite sum_rel_lift_two.
    cbn [sum_rel_term er_extend]. reflexivity.
Qed.

Definition sum_rel_product_split M D a b u v c d :=
  (exists p, D p /\ er_order M p c /\ er_multiplication M a b p /\ er_addition M u v p) \/
  (exists p, D p /\ er_order M p d /\ er_multiplication M a b p /\ er_addition M u v p).

Theorem sum_rel_product_split_denote M (classic : sum_classical) D rho a b u v c d :
  sum_rel_denote M D rho (sum_product_split a b u v c d) <->
  sum_rel_product_split M D (sum_rel_term M rho a) (sum_rel_term M rho b)
    (sum_rel_term M rho u) (sum_rel_term M rho v)
    (sum_rel_term M rho c) (sum_rel_term M rho d).
Proof.
  unfold sum_product_split, sum_rel_product_split. rewrite (sum_rel_or M classic).
  repeat rewrite (sum_rel_exists M classic). setoid_rewrite (sum_rel_and M classic).
  setoid_rewrite sum_rel_multiplication. setoid_rewrite sum_rel_addition.
  setoid_rewrite sum_rel_term_lift. cbn [sum_rel_term er_extend]. reflexivity.
Qed.

Lemma sum_rel_lift_eight M rho a b c d e f g h t :
  sum_rel_term M (er_extend M h (er_extend M g (er_extend M f (er_extend M e
    (er_extend M d (er_extend M c (er_extend M b (er_extend M a rho))))))))
    (sum_lift_term 8 t) = sum_rel_term M rho t.
Proof. unfold sum_lift_term. rewrite sum_rel_term_ren. reflexivity. Qed.

Lemma sum_rel_four_first M D rho a1 a2 b1 b2 c1 c2 d1 d2 out :
  sum_bounded_tree M D 2 (fun i => sum_rel_term M
    (er_extend M d2 (er_extend M d1 (er_extend M c2 (er_extend M c1
      (er_extend M b2 (er_extend M b1 (er_extend M a2 (er_extend M a1 rho))))))))
    (Var (7-2*i))) out <-> sum_bounded_tree M D 2 (sum_four a1 b1 c1 d1) out.
Proof. reflexivity. Qed.
Lemma sum_rel_four_second M D rho a1 a2 b1 b2 c1 c2 d1 d2 out :
  sum_bounded_tree M D 2 (fun i => sum_rel_term M
    (er_extend M d2 (er_extend M d1 (er_extend M c2 (er_extend M c1
      (er_extend M b2 (er_extend M b1 (er_extend M a2 (er_extend M a1 rho))))))))
    (Var (6-2*i))) out <-> sum_bounded_tree M D 2 (sum_four a2 b2 c2 d2) out.
Proof. reflexivity. Qed.

Lemma sum_rel_pull_exists {X : Type} (P : Prop) (Q : X -> Prop) :
  (P /\ exists x, Q x) <-> exists x, P /\ Q x.
Proof. split; [intros [HP [x HQ]]; exists x; auto|intros [x [HP HQ]]; split; [exact HP|exists x; exact HQ]]. Qed.
Lemma sum_rel_ex_iff {X : Type} (P Q : X -> Prop) :
  (forall x, P x <-> Q x) -> ((exists x, P x) <-> exists x, Q x).
Proof. intro H. split; intros [x Hx]; exists x; apply H; exact Hx. Qed.

Local Opaque sum_bounded_tree.

Theorem sum_rel_addition_formula_denote M (classic : sum_classical) (B : sum_basic_laws M)
    D rho a b c d e f :
  sum_rel_denote M D rho (sum_addition_formula a b c d e f) <->
  sum_pair_addition M D (sum_rel_term M rho a) (sum_rel_term M rho b)
    (sum_rel_term M rho c) (sum_rel_term M rho d) (sum_rel_term M rho e) (sum_rel_term M rho f).
Proof.
  unfold sum_addition_formula. rewrite (sum_rel_exists_many_denote M classic).
  cbn [map sum_rel_many]. repeat setoid_rewrite (sum_rel_and M classic).
  unfold sum_four_splits. try setoid_rewrite (sum_rel_conjunction_denote M classic B).
  repeat setoid_rewrite Forall_cons_iff. try rewrite Forall_nil_iff.
  setoid_rewrite sum_rel_addition. setoid_rewrite (sum_rel_block_denote M classic).
  setoid_rewrite sum_rel_lift_eight.
  setoid_rewrite sum_rel_four_first. setoid_rewrite sum_rel_four_second.
  unfold sum_pair_addition, sum_split.
  cbn [sum_rel_denote sum_rel_term er_extend].
  repeat setoid_rewrite sum_rel_pull_exists.
  do 8 (apply sum_rel_ex_iff; intro).
  pose proof (sum_eq_refl M B) as Hrefl. intuition.
Qed.

Print Assumptions sum_rel_exists.
Print Assumptions sum_rel_equality_formula_denote.
Print Assumptions sum_rel_order_formula_denote.
Print Assumptions sum_rel_successor_formula_denote.
Print Assumptions sum_rel_one_formula_denote.
Print Assumptions sum_rel_exponent_formula_denote.
Print Assumptions sum_rel_exists_many_denote.
Print Assumptions sum_rel_conjunction_denote.
Print Assumptions sum_rel_block_denote.
Print Assumptions sum_rel_product_split_denote.
Print Assumptions sum_rel_addition_formula_denote.
