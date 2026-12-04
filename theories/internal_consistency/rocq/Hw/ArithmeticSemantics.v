(** Constructive standard-N semantics for the actual deep arithmetic graphs.

    This is a standard-model correspondence, not an EA derivation compiler.
    Canonical bounded existentials and encoded conjunctions are interpreted
    without classical axioms: finite bounded search and decidable arithmetic
    justify the necessary elimination of double negation. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List NArith.NArith Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs BitAccess.
Set Implicit Arguments.
Open Scope N_scope.

Definition valuation := nat -> N.
Definition extend_valuation (x : N) (rho : valuation) : valuation :=
  fun k => match k with O => x | S j => rho j end.

Definition arithmetic_fn1 (f : nat) (a : N) : N :=
  match f with O => N.succ a | S O => 2 ^ a | _ => 0 end.
Definition arithmetic_fn2 (f : nat) (a b : N) : N :=
  match f with O => a + b | S O => a * b | _ => 0 end.
Fixpoint term_denote (rho : valuation) (t : term) : N :=
  match t with
  | Var k => rho k
  | Fn0 _ => 0
  | Fn1 f a => arithmetic_fn1 f (term_denote rho a)
  | Fn2 f a b => arithmetic_fn2 f (term_denote rho a) (term_denote rho b)
  end.

(** Unused foreign symbols receive fixed default interpretations. The graph
    classification theorems guarantee that the graphs use only EA symbols. *)
Fixpoint formula_denote (rho : valuation) (p : formula) : Prop :=
  match p with
  | Eq a b => term_denote rho a = term_denote rho b
  | Rel1 _ _ => False
  | Rel2 r a b => if Nat.eqb r 0 then term_denote rho a <= term_denote rho b else False
  | Rel3 _ _ _ _ => False
  | Imp p q => formula_denote rho p -> formula_denote rho q
  | Not p => ~ formula_denote rho p
  | All p => forall x, formula_denote (extend_valuation x rho) p
  end.

Theorem term_denote_ext rho tau t :
  (forall x, rho x = tau x) -> term_denote rho t = term_denote tau t.
Proof. intro H. induction t; cbn; congruence. Qed.
Theorem term_denote_ren rho f t :
  term_denote rho (ren_term f t) = term_denote (fun x => rho (f x)) t.
Proof. induction t; cbn; congruence. Qed.
Theorem term_denote_lift rho x t :
  term_denote (extend_valuation x rho) (ren_term S t) = term_denote rho t.
Proof. rewrite term_denote_ren. reflexivity. Qed.
Theorem term_denote_subst rho sigma t :
  term_denote rho (subst_term sigma t) =
  term_denote (fun x => term_denote rho (sigma x)) t.
Proof. induction t; cbn; congruence. Qed.

Theorem formula_denote_ext rho tau p :
  (forall x, rho x = tau x) -> (formula_denote rho p <-> formula_denote tau p).
Proof.
  revert rho tau. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho tau H; cbn; try tauto.
  - now rewrite (@term_denote_ext rho tau a H), (@term_denote_ext rho tau b H).
  - destruct (Nat.eqb r 0); [|tauto].
    now rewrite (@term_denote_ext rho tau a H), (@term_denote_ext rho tau b H).
  - rewrite (IHp rho tau H), (IHq rho tau H). tauto.
  - rewrite (IHp rho tau H). tauto.
  - assert (He : forall x k, extend_valuation x rho k = extend_valuation x tau k).
    { intros x [|k]; cbn; auto. }
    split; intros Hp x; specialize (Hp x).
    + apply (proj1 (IHp (extend_valuation x rho) (extend_valuation x tau) (He x))). exact Hp.
    + apply (proj2 (IHp (extend_valuation x rho) (extend_valuation x tau) (He x))). exact Hp.
Qed.

Theorem formula_denote_ren rho f p :
  formula_denote rho (ren f p) <-> formula_denote (fun x => rho (f x)) p.
Proof.
  revert rho f. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho f; cbn; try tauto.
  - now rewrite !term_denote_ren.
  - destruct (Nat.eqb r 0); [now rewrite !term_denote_ren | tauto].
  - rewrite IHp, IHq. tauto.
  - rewrite IHp. tauto.
  - assert (He : forall x k, extend_valuation x rho (up_ren f k) =
        extend_valuation x (fun j => rho (f j)) k).
    { intros x [|k]; reflexivity. }
    split; intros Hp x; specialize (Hp x).
    + apply IHp in Hp.
      apply (proj1 (@formula_denote_ext _ _ p (He x))). exact Hp.
    + apply IHp. apply (proj2 (@formula_denote_ext _ _ p (He x))). exact Hp.
Qed.

Theorem formula_denote_subst rho sigma p :
  formula_denote rho (subst sigma p) <->
  formula_denote (fun x => term_denote rho (sigma x)) p.
Proof.
  revert rho sigma. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho sigma; cbn; try tauto.
  - now rewrite !term_denote_subst.
  - destruct (Nat.eqb r 0); [now rewrite !term_denote_subst | tauto].
  - rewrite IHp, IHq. tauto.
  - rewrite IHp. tauto.
  - assert (He : forall x k,
        term_denote (extend_valuation x rho) (up_subst sigma k) =
        extend_valuation x (fun j => term_denote rho (sigma j)) k).
    { intros x [|k]; cbn; [reflexivity | apply term_denote_lift]. }
    split; intros Hp x; specialize (Hp x).
    + apply IHp in Hp.
      apply (proj1 (@formula_denote_ext _ _ p (He x))); exact Hp.
    + apply IHp. apply (proj2 (@formula_denote_ext _ _ p (He x))); exact Hp.
Qed.

Definition decidable (P : Prop) := {P} + {~ P}.
Definition arithmetic_le_dec (a b : N) : decidable (a <= b).
Proof.
  destruct (N.leb a b) eqn:H.
  - left. now apply N.leb_le.
  - right. intro Hle. apply N.leb_le in Hle. congruence.
Defined.
Lemma decidable_not P : decidable P -> decidable (~ P).
Proof. intros [H|H]; [right; tauto | now left]. Qed.
Lemma decidable_and P Q : decidable P -> decidable Q -> decidable (P /\ Q).
Proof. intros [HP|HP] [HQ|HQ]; [left | right | right | right]; tauto. Qed.
Lemma decidable_iff P Q : (P <-> Q) -> decidable Q -> decidable P.
Proof. intros H [HQ|HQ]; [left | right]; tauto. Qed.

Lemma bounded_N_exists_dec_nat (P : N -> Prop) :
  (forall x, decidable (P x)) -> forall n : nat,
  decidable (exists x, x <= N.of_nat n /\ P x).
Proof.
  intros HD n. induction n as [|n IH].
  - destruct (HD 0) as [H|H].
    + left. exists 0. split; [reflexivity | exact H].
    + right. intros [x [Hx HP]]. cbn in Hx. assert (x = 0) by lia. subst; contradiction.
  - rewrite Nat2N.inj_succ. destruct IH as [H|H].
    + left. destruct H as [x [Hx HP]]. exists x; split; [lia | exact HP].
    + destruct (HD (N.succ (N.of_nat n))) as [HP|HP].
      * left. exists (N.succ (N.of_nat n)). split; [reflexivity | exact HP].
      * right. intros [x [Hx HX]].
        destruct (arithmetic_le_dec x (N.of_nat n)) as [Hle|Hle].
        -- apply H. exists x; auto.
        -- assert (x = N.succ (N.of_nat n)) by lia. subst; contradiction.
Qed.

Theorem bounded_N_exists_dec (P : N -> Prop) b :
  (forall x, decidable (P x)) -> decidable (exists x, x <= b /\ P x).
Proof.
  intro HD. pose proof (@bounded_N_exists_dec_nat P HD (N.to_nat b)) as H.
  now rewrite N2Nat.id in H.
Qed.

Theorem bounded_not_all_not (P : N -> Prop) b :
  (forall x, decidable (P x)) ->
  ((~ forall x, x <= b -> ~ P x) <-> exists x, x <= b /\ P x).
Proof.
  intro HD. split.
  - intro H. destruct (@bounded_N_exists_dec P b HD) as [Hex|Hnone]; [exact Hex |].
    exfalso. apply H. intros x Hx HP. apply Hnone. exists x; auto.
  - intros [x [Hx HP]] H. exact (H x Hx HP).
Qed.

Theorem bounded_exists_denote rho t p :
  (forall x, decidable (formula_denote (extend_valuation x rho) p)) ->
  (formula_denote rho (bounded_exists t p) <->
    exists x, x <= term_denote rho t /\ formula_denote (extend_valuation x rho) p).
Proof.
  intro HD. unfold bounded_exists. cbn [formula_denote le term_denote].
  setoid_rewrite term_denote_lift. apply bounded_not_all_not. exact HD.
Qed.

Theorem bounded_exists_denote_dec rho t p :
  (forall x, decidable (formula_denote (extend_valuation x rho) p)) ->
  decidable (formula_denote rho (bounded_exists t p)).
Proof.
  intro HD. apply (decidable_iff (@bounded_exists_denote rho t p HD)).
  now apply bounded_N_exists_dec.
Qed.

Theorem conjunction_denote rho p q :
  decidable (formula_denote rho p) -> decidable (formula_denote rho q) ->
  (formula_denote rho (And p q) <-> formula_denote rho p /\ formula_denote rho q).
Proof. unfold And. cbn. intros [HP|HP] [HQ|HQ]; tauto. Qed.
Theorem conjunction_denote_dec rho p q :
  decidable (formula_denote rho p) -> decidable (formula_denote rho q) ->
  decidable (formula_denote rho (And p q)).
Proof.
  intros Hp Hq. apply (decidable_iff (conjunction_denote rho p q Hp Hq)).
  now apply decidable_and.
Qed.

Lemma equation_denote_dec rho a b : decidable (formula_denote rho (Eq a b)).
Proof. apply N.eq_dec. Qed.
Lemma order_denote_dec rho a b : decidable (formula_denote rho (le a b)).
Proof. apply arithmetic_le_dec. Qed.

Theorem diff_formula_denote rho c a r :
  formula_denote rho (diff_formula c a r) <->
  term_denote rho a + term_denote rho r = term_denote rho c.
Proof. reflexivity. Qed.

Lemma quotient_formula_denote_dec rho c d q :
  decidable (formula_denote rho (quotient_formula c d q)).
Proof.
  apply conjunction_denote_dec.
  - apply order_denote_dec.
  - apply decidable_not, order_denote_dec.
Qed.

Theorem quotient_formula_denote rho c d q :
  formula_denote rho (quotient_formula c d q) <->
  n_quot_graph (term_denote rho c) (term_denote rho d) (term_denote rho q).
Proof.
  unfold quotient_formula, n_quot_graph. apply conjunction_denote.
  - apply order_denote_dec.
  - apply decidable_not, order_denote_dec.
Qed.

Lemma remainder_formula_denote_dec rho c d r :
  decidable (formula_denote rho (remainder_formula c d r)).
Proof.
  apply conjunction_denote_dec.
  - apply decidable_not, order_denote_dec.
  - apply bounded_exists_denote_dec. intro q. apply equation_denote_dec.
Qed.

Theorem remainder_formula_denote rho c d r :
  formula_denote rho (remainder_formula c d r) <->
  n_rem_graph (term_denote rho c) (term_denote rho d) (term_denote rho r).
Proof.
  unfold remainder_formula, n_rem_graph.
  rewrite conjunction_denote.
  - rewrite bounded_exists_denote.
    + cbn [formula_denote term_denote le add mul arithmetic_fn2].
      setoid_rewrite term_denote_lift. reflexivity.
    + intro q. apply equation_denote_dec.
  - apply decidable_not, order_denote_dec.
  - apply bounded_exists_denote_dec. intro q. apply equation_denote_dec.
Qed.

Lemma pow2_to_nat x : pow2 (N.to_nat x) = 2 ^ x.
Proof. unfold pow2. now rewrite N2Nat.id. Qed.
Lemma arithmetic_exp_nonzero x : 2 ^ x <> 0.
Proof. apply N.pow_nonzero. discriminate. Qed.

Theorem quotient_formula_division rho c d q :
  term_denote rho d <> 0 ->
  (formula_denote rho (quotient_formula c d q) <->
    term_denote rho q = term_denote rho c / term_denote rho d).
Proof. intro Hd. rewrite quotient_formula_denote. now apply n_quot_graph_iff. Qed.
Theorem remainder_formula_modulo rho c d r :
  term_denote rho d <> 0 ->
  (formula_denote rho (remainder_formula c d r) <->
    term_denote rho r = term_denote rho c mod term_denote rho d).
Proof. intro Hd. rewrite remainder_formula_denote. now apply n_rem_graph_iff. Qed.

Lemma shift_formula_denote_dec rho c k q :
  decidable (formula_denote rho (shift_formula c k q)).
Proof. apply quotient_formula_denote_dec. Qed.
Lemma low_formula_denote_dec rho c w r :
  decidable (formula_denote rho (low_formula c w r)).
Proof. apply remainder_formula_denote_dec. Qed.

Theorem shift_formula_denote rho c k q :
  formula_denote rho (shift_formula c k q) <->
  n_quot_graph (term_denote rho c) (pow2 (N.to_nat (term_denote rho k)))
    (term_denote rho q).
Proof. unfold shift_formula. rewrite quotient_formula_denote, pow2_to_nat. reflexivity. Qed.
Theorem low_formula_denote rho c w r :
  formula_denote rho (low_formula c w r) <->
  n_rem_graph (term_denote rho c) (pow2 (N.to_nat (term_denote rho w)))
    (term_denote rho r).
Proof. unfold low_formula. rewrite remainder_formula_denote, pow2_to_nat. reflexivity. Qed.

Theorem shift_formula_halving rho c k q :
  formula_denote rho (shift_formula c k q) <->
  term_denote rho q = halve_steps (N.to_nat (term_denote rho k)) (term_denote rho c).
Proof.
  rewrite shift_formula_denote, halve_steps_div_pow2.
  apply n_quot_graph_iff. apply field_base_nonzero.
Qed.

Lemma field_formula_denote_dec rho c w i r :
  decidable (formula_denote rho (field_formula c w i r)).
Proof.
  apply bounded_exists_denote_dec. intro q. apply conjunction_denote_dec.
  - apply shift_formula_denote_dec.
  - apply low_formula_denote_dec.
Qed.

Theorem field_formula_denote rho c w i r :
  formula_denote rho (field_formula c w i r) <->
  n_field_graph (N.to_nat (term_denote rho w)) (term_denote rho c)
    (N.to_nat (term_denote rho i)) (term_denote rho r).
Proof.
  unfold field_formula, n_field_graph. rewrite bounded_exists_denote.
  - setoid_rewrite conjunction_denote.
    + setoid_rewrite shift_formula_denote. setoid_rewrite low_formula_denote.
      cbn [term_denote mul arithmetic_fn2 extend_valuation].
      setoid_rewrite term_denote_lift. rewrite N2Nat.inj_mul. reflexivity.
    + apply shift_formula_denote_dec.
    + apply low_formula_denote_dec.
  - intro q. apply conjunction_denote_dec.
    + apply shift_formula_denote_dec.
    + apply low_formula_denote_dec.
Qed.

Theorem field_formula_access rho c w i r :
  formula_denote rho (field_formula c w i r) <->
  term_denote rho r = field_at (N.to_nat (term_denote rho w)) (term_denote rho c)
    (N.to_nat (term_denote rho i)).
Proof. rewrite field_formula_denote. apply n_field_graph_iff. Qed.

Theorem bit_formula_denote rho c i b :
  formula_denote rho (bit_formula c i b) <->
  term_denote rho b = bit_value (bit_at (term_denote rho c) (N.to_nat (term_denote rho i))).
Proof. unfold bit_formula. rewrite field_formula_denote. apply n_bit_graph_iff. Qed.

Theorem bit_formula_boolean rho c i b :
  formula_denote rho (bit_formula c i b) ->
  term_denote rho b = 0 \/ term_denote rho b = 1.
Proof.
  rewrite bit_formula_denote. intro H.
  unfold bit_value in H. destruct (bit_at _ _); [right | left]; exact H.
Qed.

Theorem shift_formula_word_suffix rho c k q prefix suffix :
  term_denote rho c = word_code (prefix ++ suffix) ->
  term_denote rho k = N.of_nat (length suffix) ->
  (formula_denote rho (shift_formula c k q) <-> term_denote rho q = word_code prefix).
Proof.
  intros Hc Hk. rewrite shift_formula_halving, Hc, Hk, Nat2N.id.
  now rewrite halve_steps_suffix.
Qed.

Theorem bit_formula_word_position rho c i b prefix value suffix :
  term_denote rho c = word_code (prefix ++ value :: suffix) ->
  term_denote rho i = N.of_nat (length suffix) ->
  (formula_denote rho (bit_formula c i b) <-> term_denote rho b = bit_value value).
Proof.
  intros Hc Hi. rewrite bit_formula_denote, Hc, Hi, Nat2N.id.
  change (term_denote rho b = bit_value (bit_at (word_code (prefix ++ (value :: nil) ++ suffix))
    (length suffix)) <-> term_denote rho b = bit_value value).
  now rewrite bit_at_word_position.
Qed.

Theorem field_formula_pack rho c w i r width digits index :
  digits_bounded (field_base width) digits ->
  term_denote rho c = pack_fields width digits ->
  term_denote rho w = N.of_nat width -> term_denote rho i = N.of_nat index ->
  (formula_denote rho (field_formula c w i r) <-> term_denote rho r = nth index digits 0).
Proof.
  intros Hd Hc Hw Hi. rewrite field_formula_access, Hc, Hw, Hi, !Nat2N.id.
  now rewrite field_at_pack.
Qed.

Print Assumptions term_denote_ren.
Print Assumptions term_denote_subst.
Print Assumptions formula_denote_ren.
Print Assumptions formula_denote_subst.
Print Assumptions bounded_N_exists_dec.
Print Assumptions bounded_exists_denote.
Print Assumptions conjunction_denote.
Print Assumptions quotient_formula_denote.
Print Assumptions remainder_formula_denote.
Print Assumptions field_formula_denote.
Print Assumptions bit_formula_denote.
Print Assumptions bit_formula_word_position.
Print Assumptions field_formula_pack.
