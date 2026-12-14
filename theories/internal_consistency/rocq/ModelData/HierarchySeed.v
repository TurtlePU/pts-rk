(** Standard numeral witnesses for the literal fixed table checker. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Uniform Require Import Language GroundLogic.
From Uniform Require FiniteTable Validation.
From AppendixA Require FiniteCodes.
From TableHierarchy Require Check.
From ModelPacking Require Reflection.
From ModelData Require Table Auxiliary.
Import ListNotations.

Local Abbreviation rank k a := (FiniteCodes.hull (S k) a).
Definition cell k c a b z : Prop := match c with
 | Check.member => FiniteCodes.member a b
 | Check.image => b = rank k a
 | Check.included => FiniteCodes.subset a b
 | Check.winner => z = Auxiliary.winner k a b
 | Check.counter => z = Auxiliary.counter k a b end.

(** The semantics of object variables uses the very same register updates
    as the arithmetic checker. All other registers are preserved. *)
Fixpoint query k v q : Prop :=
 let x := fun i => v (20+i) in match q with
 | Check.bit c i j t => cell k c (x i) (x j) (x t)
 | Check.same i j => x i = x j
 | Check.bottom => False
 | Check.both p r => query k v p /\ query k v r
 | Check.arr p r => query k v p -> query k v r
 | Check.every i p => forall a, a <= Table.top k -> query k (set v (20+i) a) p
 | Check.some_ i p => exists a, a <= Table.top k /\ query k (set v (20+i) a) p end.

Definition ready k v :=
  (forall i, i < 8 -> v i = Auxiliary.fields k i) /\
  (forall i, v (20+i) <= Table.top k).
Lemma update k v i a (ok : ready k v) (fit : a <= Table.top k) :
  ready k (set v (20+i) a).
Proof.
  destruct ok as [params vars]; split; intro j; unfold set.
  - intro small. rewrite (proj2 (Nat.eqb_neq j (20+i)) ltac:(lia)). now apply params.
  - destruct (20+j =? 20+i); auto.
Qed.

Lemma read_cell k v c i j z (bank : ready k v) :
  Validation.holds v (Check.expand (Check.bit c i j z)) <->
  cell k c (v (20+i)) (v (20+j)) (v (20+z)).
Proof.
  destruct bank as [params vars].
  destruct c; cbn [Check.expand Check.field cell]; rewrite Validation.row_iff
    by (first [discriminate|intro; reflexivity]).
  - rewrite (params 1 ltac:(lia)), (params 2 ltac:(lia)).
    apply (Table.read k Table.memberb); apply Table.top_spec,vars.
  - rewrite (params 1 ltac:(lia)), (params 3 ltac:(lia)).
    rewrite <- Nat.eqb_eq. apply (Table.read k (Table.hierb k)); apply Table.top_spec,vars.
  - rewrite (params 1 ltac:(lia)), (params 4 ltac:(lia)). apply Auxiliary.subset_row; apply vars.
  - rewrite (params 5 ltac:(lia)), (params 6 ltac:(lia)).
    apply (Auxiliary.pointer_read k (Auxiliary.winner k)); [apply vars|apply vars|apply vars|intros; apply Auxiliary.choose_fit].
  - rewrite (params 5 ltac:(lia)), (params 7 ltac:(lia)).
    apply (Auxiliary.pointer_read k (Auxiliary.counter k)); [apply vars|apply vars|apply vars|intros; apply Auxiliary.choose_fit].
Qed.

Lemma read_query k q : forall v, ready k v -> (Validation.holds v (Check.expand q) <-> query k v q).
Proof.
  induction q; intros v ok; try apply read_cell,ok; try reflexivity.
  - cbn [Check.expand Validation.holds query]. now rewrite IHq1,IHq2 by exact ok.
  - cbn [Check.expand Validation.holds query]. now rewrite IHq1,IHq2 by exact ok.
  - cbn [Check.expand query]. unfold Check.top. rewrite Reflection.all_eval by lia.
    rewrite (proj1 ok 0 ltac:(lia)). split; intros all a fit; apply IHq;
      try apply (update k v i a ok fit); now apply all.
  - cbn [Check.expand query]. unfold Check.top. rewrite Reflection.ex_eval by lia.
    rewrite (proj1 ok 0 ltac:(lia)). split; intros [a [fit h]]; exists a; split;
      try exact fit; apply IHq; auto using update.
Qed.

Lemma standard_clause k v p (listed : In p Check.clauses) : query k v p.
Proof.
  destruct listed as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
  - intros a fit. exists (rank k a); split; [apply Table.top_spec, FiniteCodes.hull_bound, Table.top_spec,fit|reflexivity].
  - intros a A b B h H. change (b = rank k a -> h = rank k a -> b = h). congruence.
  - intros a A b B. exists (Auxiliary.winner k a b); split; [apply Auxiliary.choose_fit|reflexivity].
  - intros b B h H. exists (Auxiliary.counter k b h); split; [apply Auxiliary.choose_fit|reflexivity].
  - intros b B h H u U. change (FiniteCodes.subset b h -> FiniteCodes.member u b -> FiniteCodes.member u h).
    auto.
  - intros b B h H u U. change (~FiniteCodes.subset b h -> u = Auxiliary.counter k b h ->
      FiniteCodes.member u b /\ ~ FiniteCodes.member u h).
    intros no ->. apply Auxiliary.counters; [apply Table.top_spec,B|exact no].
  - intros a A b B ra RA z Z rz RZ. change (ra = rank k a -> FiniteCodes.member b ra ->
      z = Auxiliary.winner k a b -> rz = rank k z ->
      FiniteCodes.member z a /\ FiniteCodes.subset b rz).
    intros -> edge -> ->. apply Auxiliary.wins; [apply Table.top_spec,A|exact edge].
  - intros a A b B ra RA z Z rz RZ. change (ra = rank k a -> FiniteCodes.member z a ->
      rz = rank k z -> FiniteCodes.subset b rz -> FiniteCodes.member b ra).
    intros -> edge -> sub. apply (proj2 (FiniteCodes.hull_law (S k) a b (proj1 (Table.top_spec k a) A))).
    now exists z.
Qed.

Lemma seed_ready k : ready k (Auxiliary.fields k).
Proof. split; [reflexivity|intro i; change (0 <= Table.top k); lia]. Qed.

Theorem validated k : Validation.holds (Auxiliary.fields k) Check.validator.
Proof.
  unfold Check.validator. assert (each : forall qs, incl qs Check.clauses ->
    Validation.holds (Auxiliary.fields k) (fold_right Both (Eq (N 0) (N 0)) (map Check.expand qs))).
  { induction qs as [|p qs ih]; intro sub; [reflexivity|]. split.
    - apply (proj2 (read_query k p _ (seed_ready k))),standard_clause,sub; now left.
    - apply ih; intros s inside; apply sub; now right. }
  apply each, incl_refl.
Qed.

Lemma bounded_query q : Reflection.bounded (Check.expand q).
Proof.
  induction q; cbn [Check.expand].
  - destruct c; apply Reflection.b_ex; first [discriminate|apply Reflection.b_eq].
  - apply Reflection.b_eq.
  - apply Reflection.b_bot.
  - now apply Reflection.b_both.
  - now apply Reflection.b_arr.
  - apply Reflection.b_all; [lia|assumption].
  - apply Reflection.b_ex; [lia|assumption].
Qed.

Lemma bounded_validator : Reflection.bounded Check.validator.
Proof.
  unfold Check.validator. generalize Check.clauses. induction l; [apply Reflection.b_eq|].
  apply Reflection.b_both; [apply bounded_query|assumption].
Qed.

Theorem checked k : proves (Auxiliary.fields k) Check.validator.
Proof. exact (proj1 (Reflection.ground _ bounded_validator _) (validated k)). Qed.

Print Assumptions read_cell.
Print Assumptions validated.
Print Assumptions checked.
