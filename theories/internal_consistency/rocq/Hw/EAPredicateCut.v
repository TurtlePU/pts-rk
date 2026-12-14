(** Bounded predicate matrices are absolute on initial segments.
    Bounds are variables because the source language is TPred.  No closure
    under addition, multiplication or exponentiation is assumed. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories RelationalInterpretation
  EARelationalSemantics SumRelationalSemantics EAPredicateNormalization.
Unset Implicit Arguments.

Definition epn_initial_segment M (D : er_carrier M -> Prop) :=
  forall x y, er_order M x y -> D y -> D x.
Definition epn_values_in M (D : er_carrier M -> Prop) n (rho : er_valuation M) :=
  forall i, i < n -> D (rho i).

Theorem epn_domain_equiv M D E p : (forall x, D x <-> E x) -> forall rho,
  sum_rel_denote M D rho p <-> sum_rel_denote M E rho p.
Proof.
  intro H. induction p; intro rho; cbn [sum_rel_denote]; try reflexivity.
  - now rewrite IHp1, IHp2.
  - now rewrite IHp.
  - split; intros A x Hx.
    + apply (proj1 (IHp (er_extend M x rho))), A, (proj2 (H x)), Hx.
    + apply (proj2 (IHp (er_extend M x rho))), A, (proj1 (H x)), Hx.
Qed.

Theorem epn_ex_prefix_mono M (classic : sum_classical) D E n p :
  (forall x, D x -> E x) ->
  (forall rho, sum_rel_denote M D rho p -> sum_rel_denote M E rho p) ->
  forall rho, sum_rel_denote M D rho (epn_ex n p) ->
    sum_rel_denote M E rho (epn_ex n p).
Proof.
  intros Hdomain Hmatrix. induction n; intros rho H; cbn [epn_ex] in *.
  - now apply Hmatrix.
  - apply (proj1 (epn_ex_denote M classic D rho _)) in H as [x [Hx Hp]].
    apply (proj2 (epn_ex_denote M classic E rho _)).
    exists x. split; [now apply Hdomain|now apply IHn].
Qed.

Theorem epn_bounded_absolute M D p :
  epn_initial_segment M D -> bounded p -> formula_wf TPred p = true ->
  forall n rho, scoped n p = true -> epn_values_in M D n rho ->
  (sum_rel_denote M D rho p <-> sum_rel_denote M (fun _ => True) rho p).
Proof.
  intros HD Hp. induction Hp; intros Hw n rho Hscope Hvals;
    try reflexivity.
  - cbn [formula_wf scoped sum_rel_denote] in *.
    now rewrite (IHHp Hw n rho Hscope Hvals).
  - cbn [formula_wf scoped sum_rel_denote] in *.
    apply andb_true_iff in Hw as [Hw1 Hw2].
    apply andb_true_iff in Hscope as [Hs1 Hs2].
    now rewrite (IHHp1 Hw1 n rho Hs1 Hvals), (IHHp2 Hw2 n rho Hs2 Hvals).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Ht Hw].
    apply andb_true_iff in Ht as [_ Ht].
    destruct (predicate_term_is_variable t Ht) as [j ->].
    destruct j as [|j]; [discriminate|].
    cbn [scoped scoped_term] in Hscope.
    apply andb_true_iff in Hscope as [Hbounds Hbody_scope].
    apply andb_true_iff in Hbounds as [_ Hj].
    apply Nat.ltb_lt in Hj.
    cbn [sum_rel_denote sum_rel_term er_extend]. split; intros Hbody x Hx.
    + intros Hle.
      assert (Hext : epn_values_in M D (S n) (er_extend M x rho)).
      { intros [|i] Hi; cbn [er_extend].
        - apply (HD x (rho j)); [exact Hle|apply Hvals; lia].
        - apply Hvals; lia. }
      apply (proj1 (IHHp Hw (S n) (er_extend M x rho) Hbody_scope Hext)).
      apply Hbody; [apply (HD x (rho j)); [exact Hle|apply Hvals; lia]|exact Hle].
    + intros Hle.
      assert (Hext : epn_values_in M D (S n) (er_extend M x rho)).
      { intros [|i] Hi; cbn [er_extend]; [exact Hx|apply Hvals; lia]. }
      apply (proj2 (IHHp Hw (S n) (er_extend M x rho) Hbody_scope Hext)).
      exact (Hbody x I Hle).
Qed.

Theorem epn_ex_cut_sound M (classic : sum_classical) D p :
  epn_initial_segment M D -> bounded p -> formula_wf TPred p = true ->
  forall n k rho, scoped (k+n) p = true -> epn_values_in M D k rho ->
  sum_rel_denote M D rho (epn_ex n p) ->
  sum_rel_denote M (fun _ => True) rho (epn_ex n p).
Proof.
  intros HD Hp Hw n. induction n as [|n IH]; intros k rho Hs Hv H.
  - cbn [epn_ex] in *. rewrite Nat.add_0_r in Hs.
    exact (proj1 (epn_bounded_absolute M D p HD Hp Hw k rho Hs Hv) H).
  - cbn [epn_ex] in *.
    apply (proj1 (epn_ex_denote M classic D rho _)) in H as [x [Hx H]].
    apply (proj2 (epn_ex_denote M classic (fun _ => True) rho _)).
    exists x. split; [exact I|]. apply (IH (S k) (er_extend M x rho)).
    + replace (S k+n) with (k+S n) by lia. exact Hs.
    + intros [|i] Hi; cbn [er_extend]; [exact Hx|apply Hv; lia].
    + exact H.
Qed.

Theorem epn_prefix_dual M (classic : sum_classical) D n p rho :
  sum_rel_denote M D rho (epn_all n (Not p)) <->
  ~ sum_rel_denote M D rho (epn_ex n p).
Proof.
  revert rho. induction n; intro rho; cbn [epn_all epn_ex]; [reflexivity|].
  rewrite (epn_ex_denote M classic). cbn [sum_rel_denote].
  setoid_rewrite IHn. firstorder.
Qed.

Theorem epn_negative_cut M (classic : sum_classical) D n p rho :
  epn_initial_segment M D -> bounded p -> formula_wf TPred p = true ->
  scoped n p = true ->
  sum_rel_denote M (fun _ => True) rho (epn_negative_sentence n p) ->
  sum_rel_denote M D rho (epn_negative_sentence n p).
Proof.
  intros HD Hp Hw Hs H. unfold epn_negative_sentence in *.
  apply (proj2 (epn_prefix_dual M classic D n p rho)). intro Hbad.
  apply (proj1 (epn_prefix_dual M classic (fun _ => True) n p rho) H).
  exact (epn_ex_cut_sound M classic D p HD Hp Hw n 0 rho Hs
    ltac:(intros i Hi; lia) Hbad).
Qed.

Print Assumptions epn_bounded_absolute.
Print Assumptions epn_ex_cut_sound.
Print Assumptions epn_negative_cut.
Print Assumptions epn_ex_prefix_mono.
