(** Bounded Boolean diagrams over pairs and triples.  Addresses and table
    capacities are explicit EA terms; standard semantics use the frozen bits. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BitAccess ArithmeticGraphs ArithmeticSemantics
  TraceFormulas EAProofSyntaxTable.
Set Implicit Arguments.
Open Scope N_scope.

Definition eapt_pair C x y := x * N.succ C + y.
Definition eapt_triple C d x y := eapt_pair C (eapt_pair C d x) y.
Definition eapt_square C := N.succ C * N.succ C.
Definition eapt_cube C := eapt_square C * N.succ C.

Lemma eapt_pair_bound C x y : x <= C -> y <= C -> eapt_pair C x y < eapt_square C.
Proof. unfold eapt_pair, eapt_square. nia. Qed.
Lemma eapt_triple_bound C d x y : d <= C -> x <= C -> y <= C ->
  eapt_triple C d x y < eapt_cube C.
Proof. intros. pose proof (eapt_pair_bound H H0). unfold eapt_triple, eapt_pair, eapt_cube in *. nia. Qed.
Lemma eapt_pair_div C x y : y <= C -> eapt_pair C x y / N.succ C = x.
Proof. intro Hy. symmetry. apply N.div_unique with (r:=y); unfold eapt_pair; nia. Qed.
Lemma eapt_pair_mod C x y : y <= C -> eapt_pair C x y mod N.succ C = y.
Proof. intro Hy. symmetry. apply N.mod_unique with (q:=x); unfold eapt_pair; nia. Qed.

Theorem eapt_table2_realizes C (f : N -> N -> bool) :
  exists table, table < 2 ^ N.succ (eapt_square C) /\ forall x y,
    x <= C -> y <= C -> bit_at table (N.to_nat (eapt_pair C x y)) = f x y.
Proof.
  destruct (eap_table_realizes (eapt_square C)
    (fun i => f (i / N.succ C) (i mod N.succ C))) as [table [Ht H]].
  exists table. split; [exact Ht|]. intros x y Hx Hy.
  rewrite H by (pose proof (eapt_pair_bound Hx Hy); lia).
  now rewrite eapt_pair_div, eapt_pair_mod.
Qed.

Theorem eapt_table3_realizes C (f : N -> N -> N -> bool) :
  exists table, table < 2 ^ N.succ (eapt_cube C) /\ forall d x y,
    d <= C -> x <= C -> y <= C ->
    bit_at table (N.to_nat (eapt_triple C d x y)) = f d x y.
Proof.
  destruct (eap_table_realizes (eapt_cube C)
    (fun i => f ((i / N.succ C) / N.succ C)
      ((i / N.succ C) mod N.succ C) (i mod N.succ C))) as [table [Ht H]].
  exists table. split; [exact Ht|]. intros d x y Hd Hx Hy.
  rewrite H by (pose proof (eapt_triple_bound Hd Hx Hy); lia).
  unfold eapt_triple. now rewrite !eapt_pair_div, !eapt_pair_mod by assumption.
Qed.

Definition eapt_pair_term C x y := add (mul x (succ C)) y.
Definition eapt_triple_term C d x y := eapt_pair_term C (eapt_pair_term C d x) y.
Definition eapt_square_term C := mul (succ C) (succ C).
Definition eapt_cube_term C := mul (eapt_square_term C) (succ C).
Definition eapt_selected2 table C x y := eap_selected_formula table (eapt_pair_term C x y).
Definition eapt_selected3 table C d x y := eap_selected_formula table (eapt_triple_term C d x y).

Lemma eapt_selected2_denote rho table C x y : formula_denote rho (eapt_selected2 table C x y) <->
  bit_at (term_denote rho table)
    (N.to_nat (eapt_pair (term_denote rho C) (term_denote rho x) (term_denote rho y))) = true.
Proof. apply eap_selected_denote. Qed.
Lemma eapt_selected3_denote rho table C d x y : formula_denote rho (eapt_selected3 table C d x y) <->
  bit_at (term_denote rho table)
    (N.to_nat (eapt_triple (term_denote rho C) (term_denote rho d)
      (term_denote rho x) (term_denote rho y))) = true.
Proof. apply eap_selected_denote. Qed.

Definition eapt_slots (r d n o : term) i :=
  match i with O => o | S O => n | S (S O) => d | _ => r end.
Definition eapt_values (r d n o : N) i :=
  match i with O => o | S O => n | S (S O) => d | _ => r end.
Definition eapt_apply R r d n o := subst (eapt_slots r d n o) R.
Definition eapt_variable R r d n o := formula_denote (eapt_values r d n o) R.

Lemma eapt_apply_denote rho R r d n o :
  formula_denote rho (eapt_apply R r d n o) <->
  eapt_variable R (term_denote rho r) (term_denote rho d)
    (term_denote rho n) (term_denote rho o).
Proof.
  unfold eapt_apply, eapt_variable. rewrite formula_denote_subst.
  apply formula_denote_ext. intros [|[|[|i]]]; reflexivity.
Qed.

Lemma eapt_apply_bounded R r d n o : bounded R -> bounded (eapt_apply R r d n o).
Proof. apply bounded_subst. Qed.
Lemma eapt_apply_language R r d n o : formula_wf TEA R = true ->
  term_wf TEA r = true -> term_wf TEA d = true -> term_wf TEA n = true -> term_wf TEA o = true ->
  formula_wf TEA (eapt_apply R r d n o) = true.
Proof. intros HR Hr Hd Hn Ho. apply formula_wf_subst; [intros [|[|[|i]]]; assumption|exact HR]. Qed.

Print Assumptions eapt_table2_realizes.
Print Assumptions eapt_table3_realizes.
Print Assumptions eapt_apply_denote.
