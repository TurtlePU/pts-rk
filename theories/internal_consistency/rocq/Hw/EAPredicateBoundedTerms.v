(** Predicate-only term graphs with an explicit bound for every witness.
    The bound term sums all source subterm values, including intermediate
    values that may exceed the final value of a multiplication. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAPredicateNormalization.
Unset Implicit Arguments.

Fixpoint epb_term_bound (t : term) : term :=
  match t with
  | Var i => Var i
  | Fn0 f => Fn0 f
  | Fn1 f a => add (Fn1 f a) (epb_term_bound a)
  | Fn2 f a b => add (Fn2 f a b) (add (epb_term_bound a) (epb_term_bound b))
  end.

Fixpoint epb_term_graph (t : term) (f : nat -> nat) (out cap : nat) : formula :=
  And (le (Var out) (Var cap))
    (match t with
    | Var i => Eq (Var (f i)) (Var out)
    | Fn0 _ => Rel1 0 (Var out)
    | Fn1 op a => bounded_exists (Var cap)
        (And (epb_term_graph a (epn_lift_slots f) 0 (S cap))
          (Rel2 (match op with 0 => 1 | _ => 2 end) (Var 0) (Var (S out))))
    | Fn2 op a b => bounded_exists (Var cap) (bounded_exists (Var (S cap))
        (And (epb_term_graph a (epn_lift_slots (epn_lift_slots f)) 1 (S (S cap)))
          (And (epb_term_graph b (epn_lift_slots (epn_lift_slots f)) 0 (S (S cap)))
            (Rel3 (match op with 0 => 0 | _ => 1 end)
              (Var 1) (Var 0) (Var (S (S out)))))))
    end).

Theorem epb_term_bound_language t : term_wf TEA t = true -> term_wf TEA (epb_term_bound t) = true.
Proof.
  induction t; cbn [epb_term_bound]; try tauto.
  - cbn [term_wf] in *. intro H. apply andb_true_iff in H as [Hf Ht].
    unfold add. cbn [term_wf]. now rewrite Hf, Ht, (IHt Ht).
  - cbn [term_wf] in *. intro H.
    apply andb_true_iff in H as [Hfa Hb]. apply andb_true_iff in Hfa as [Hf Ha].
    unfold add. cbn [term_wf]. now rewrite Hf, Ha, Hb, (IHt1 Ha), (IHt2 Hb).
Qed.

Theorem epb_term_bound_scoped t n : scoped_term n t = true -> scoped_term n (epb_term_bound t) = true.
Proof.
  induction t; cbn [epb_term_bound]; try tauto.
  - cbn [scoped_term add]. intro H. now rewrite H, (IHt H).
  - cbn [scoped_term add]. intro H. apply andb_true_iff in H as [Ha Hb].
    now rewrite Ha, Hb, (IHt1 Ha), (IHt2 Hb).
Qed.

Theorem epb_term_graph_language t f out cap : formula_wf TPred (epb_term_graph t f out cap) = true.
Proof.
  revert f out cap. induction t; intros f out cap;
    cbn [epb_term_graph And bounded_exists formula_wf term_wf le ren_term]; try reflexivity.
  - rewrite IHt. destruct n; reflexivity.
  - rewrite IHt1, IHt2. destruct n; reflexivity.
Qed.

Theorem epb_term_graph_bounded t f out cap : bounded (epb_term_graph t f out cap).
Proof.
  revert f out cap. induction t; intros f out cap; cbn [epb_term_graph];
    apply arithmetic_bounded_and; [apply B_Rel2| |apply B_Rel2| |apply B_Rel2| |apply B_Rel2|].
  - apply B_Eq.
  - apply B_Rel1.
  - apply bounded_exists_bounded, arithmetic_bounded_and; [apply IHt|apply B_Rel2].
  - apply bounded_exists_bounded, bounded_exists_bounded, arithmetic_bounded_and; [apply IHt1|].
    apply arithmetic_bounded_and; [apply IHt2|apply B_Rel3].
Qed.

Theorem epb_term_graph_delta0 t f out cap : delta0b TPred (epb_term_graph t f out cap) = true.
Proof. apply delta0b_correct. split; [apply epb_term_graph_language|apply epb_term_graph_bounded]. Qed.

Theorem epb_term_graph_scoped t n m f out cap : scoped_term n t = true ->
  (forall i, i < n -> f i < m) -> out < m -> cap < m ->
  scoped m (epb_term_graph t f out cap) = true.
Proof.
  revert n m f out cap. induction t; intros bound m f out cap Hs Hf Ho HC;
    cbn [epb_term_graph And scoped].
  all: assert (Hbounds : scoped m (le (Var out) (Var cap)) = true)
    by (cbn [le scoped scoped_term]; apply andb_true_iff; split; apply Nat.ltb_lt; assumption).
  all: rewrite Hbounds; cbn [andb].
  - cbn [scoped_term] in Hs. apply Nat.ltb_lt in Hs.
    cbn [scoped scoped_term]. apply andb_true_iff; split; apply Nat.ltb_lt; auto.
  - cbn [scoped scoped_term]. now apply Nat.ltb_lt.
  - apply bounded_exists_scoped; [cbn; now apply Nat.ltb_lt|].
    cbn [And scoped]. rewrite (IHt bound (S m) (epn_lift_slots f) 0 (S cap) Hs).
    + cbn [scoped_term]. destruct n; cbn; apply Nat.ltb_lt; lia.
    + intros i Hi. unfold epn_lift_slots. specialize (Hf i Hi). lia.
    + lia.
    + lia.
  - cbn [scoped_term] in Hs. apply andb_true_iff in Hs as [Ha Hb].
    apply bounded_exists_scoped; [cbn; now apply Nat.ltb_lt|].
    apply bounded_exists_scoped; [cbn; apply Nat.ltb_lt; lia|].
    cbn [And scoped]. rewrite (IHt1 bound (S (S m))
      (epn_lift_slots (epn_lift_slots f)) 1 (S (S cap)) Ha),
      (IHt2 bound (S (S m)) (epn_lift_slots (epn_lift_slots f)) 0 (S (S cap)) Hb).
    + cbn [scoped_term]. destruct n; cbn; apply Nat.ltb_lt; lia.
    + intros i Hi. unfold epn_lift_slots. specialize (Hf i Hi). lia.
    + lia.
    + lia.
    + intros i Hi. unfold epn_lift_slots. specialize (Hf i Hi). lia.
    + lia.
    + lia.
Qed.

Print Assumptions epb_term_graph_delta0.
Print Assumptions epb_term_graph_scoped.
