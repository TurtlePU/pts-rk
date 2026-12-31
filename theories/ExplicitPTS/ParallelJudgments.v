From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactViews CompactMachine MarkedCursor.
Import ListNotations.

(** Products are the only dependencies between classifier shapes. At a
    nonproduct the fields, declaration and erasures determine the shape
    independently of the truth values of all subordinate obligations. *)
Inductive ranks := boundary (r : option nat) | products (domain codomain : ranks).
Fixpoint rank_value q := match q with boundary r => r | products a b =>
  match rank_value a,rank_value b with Some i,Some j => Some (Nat.max (S i) j) | _,_ => None end end.
Fixpoint rank_nodes q := match q with boundary _ => 1 | products a b => S (rank_nodes a+rank_nodes b) end.
Inductive origin := inline_field | statement_field (id : nat).
Inductive candidate := descriptor (wherefrom : origin) (v : option borrowed) | product_rank (q : ranks).
Definition rank_view x := option_map (fun i => plain (rank i)) x.
Definition materialize q := match q with descriptor _ v => v | product_rank r => rank_view (rank_value r) end.
Definition rank_expression q := match q with descriptor _ v => boundary (demand_rank v) | product_rank r => r end.
Lemma rank_shape q : rank_value (rank_expression q) = demand_rank (materialize q).
Proof. destruct q; simpl; [reflexivity|destruct (rank_value q); reflexivity]. Qed.
Definition mass q := match q with descriptor _ _ => 1 | product_rank r => rank_nodes r end.

Inductive request := wants_rank (src : candidate) | wants_type (src : candidate) (src_target : origin) (T : tree)
  | check_paths (l r : prepared_path) | check_bit (b : bool).
Definition bit_of r := match r with
  | wants_rank q => match rank_value (rank_expression q) with Some _ => true | None => false end
  | wants_type q _ T => demand_value (materialize q) T
  | check_paths l r => out (path_compare l r)
  | check_bit b => b end.
Definition rank_weight r := match r with wants_rank q | wants_type q _ _ => mass q | _ => 0 end.
Definition rank_total := fold_right (fun r n => rank_weight r + n) 0.
Record plan := Plan { erasure : tree; classifier : candidate; obligations : list request }.
Definition project_result (p : plan) : result := Result (erasure p)
  (if forallb bit_of (obligations p) then materialize (classifier p) else None).

Fixpoint plan_code c h (L G : CompactMachine.bank) : plan := match c with
  | occurrence nm => Plan nm (descriptor inline_field (read_occ h L G nm)) []
  | sort_code r => Plan (rank r) (descriptor inline_field (Some (plain (rank 0)))) []
  | product_code a b => let x := plan_code a h L G in let y := plan_code b (S h) (store L h (erasure x)) G in
    Plan (node prod_tag (erasure x) (erasure y))
      (product_rank (products (rank_expression (classifier x)) (rank_expression (classifier y))))
      (obligations x ++ obligations y)
  | lambda_code a B b => let x := plan_code a h L G in let y := plan_code b (S h) (store L h (erasure x)) G in
    Plan (node lam_tag (erasure x) (erasure y)) (descriptor inline_field (Some (plain (node prod_tag (erasure x) B))))
      (wants_rank (classifier x) :: wants_type (classifier y) inline_field B :: obligations x ++ obligations y)
  | application_code A B f a => let x := plan_code f h L G in let y := plan_code a h L G in
    Plan (node app_tag (erasure x) (erasure y)) (descriptor inline_field (Some (beta B (erasure y))))
      (wants_type (classifier x) inline_field (node prod_tag A B) :: wants_type (classifier y) inline_field A ::
        obligations x ++ obligations y)
  | cast_code t d l r => let x := plan_code t h L G in let y := plan_code d h L G in
    Plan (erasure x) (descriptor inline_field (Some (plain (erasure y))))
      (wants_rank (classifier y) :: wants_type (classifier x) inline_field (fst l) ::
       wants_type (descriptor inline_field (Some (plain (erasure y)))) inline_field (fst r) ::
       check_paths l r :: obligations x ++ obligations y)
  | use_code i a => let x := plan_code a h L G in let u := node app_tag (symbol i) (erasure x) in match G i with
    | node prod_tag A B => Plan u (descriptor (statement_field i) (Some (beta B (erasure x))))
        (wants_type (classifier x) (statement_field i) A :: obligations x)
    | _ => Plan u (descriptor (statement_field i) None) (check_bit false :: obligations x) end end.

Lemma plan_erase p : erased (project_result p) = erasure p.
Proof. reflexivity. Qed.
Lemma projected_answer p : inferred (project_result p) =
  if forallb bit_of (obligations p) then materialize (classifier p) else None.
Proof. reflexivity. Qed.

Theorem independent_checks c : forall h L G, out (execute c h L G) = project_result (plan_code c h L G).
Proof.
  induction c; intros h L G; cbn [execute sequence pure out plan_code]; try reflexivity.
  all: repeat match goal with
    | I : forall _ _ _, _, x : code |- context[out (execute ?c ?h ?l ?g)] => rewrite (I h l g)
    end; rewrite ?plan_erase, ?compare_output.
  all: try match goal with gb : CompactMachine.bank |- context[match ?gb ?i with rank _ => _ | _ => _ end] => destruct (gb i) as [r|j|k|o A B]; try destruct o end.
  all: cbn [sequence pure out]; rewrite ?compare_output; unfold project_result at 1 || idtac.
  all: unfold project_result, combine_product; cbn [erased inferred classifier erasure obligations materialize forallb bit_of rank_value rank_view];
    rewrite ?forallb_app, ?rank_shape; f_equal.
  all: repeat match goal with
    | |- context[forallb bit_of ?ob] => destruct (forallb bit_of ob)
    | |- context[demand_rank (materialize ?q)] => destruct (demand_rank (materialize q))
    | |- context[demand_value (materialize ?q) ?t] => destruct (demand_value (materialize q) t)
    | |- context[out (path_compare ?l ?r)] => destruct (out (path_compare l r))
    end; cbn [demand_rank demand_value andb option_map]; try reflexivity.
  all: now rewrite andb_false_r.
Qed.
Lemma rank_total_app xs ys : rank_total (xs++ys) = rank_total xs + rank_total ys.
Proof. induction xs; simpl; lia. Qed.
Lemma mass_expression q : rank_nodes (rank_expression q) = mass q.
Proof. destruct q; reflexivity. Qed.
Fixpoint proof_nodes c := match c with occurrence _ | sort_code _ => 1
  | use_code _ a => S (proof_nodes a)
  | product_code a b | lambda_code a _ b | cast_code a b _ _ | application_code _ _ a b => S (proof_nodes a+proof_nodes b) end.
Theorem product_forest_budget c : forall h L G, let p := plan_code c h L G in
  rank_total (obligations p) + mass (classifier p) <= 2 * proof_nodes c.
Proof.
  induction c; intros h L G; cbn [plan_code]; try match goal with gb : CompactMachine.bank |- context[match ?gb ?i with rank _ => _ | _ => _ end] => destruct (gb i) as [r|j|k|o A B]; try destruct o end;
    cbn [classifier obligations rank_total fold_right rank_weight mass proof_nodes rank_nodes]; rewrite ?rank_total_app, ?mass_expression.
  all: repeat match goal with
    | I : forall _ _ _, _, x : code |- context[plan_code ?c ?h ?l ?g] =>
      let K := fresh in pose proof (I h l g) as K; lazymatch type of K with context[plan_code c h l g] => clear I end
    end.
  all: unfold rank_total in *; rewrite ?fold_right_app; try lia.
Qed.

Fixpoint entries f := match f with empty_lib => 0 | next_entry p _ _ => S (entries p) end.
Fixpoint declarations f := match f with empty_lib => blank_bank | next_entry p _ T => store (declarations p) (entries p) T end.
Fixpoint requests f := match f with empty_lib => [] | next_entry p c T =>
  let q := plan_code c 0 blank_bank (declarations p) in
  wants_type (classifier q) inline_field T :: obligations q ++ requests p end.
Theorem file_independence f : let v := out (verify f) in
  count v = entries f /\ statements v = declarations f /\ accepted v = forallb bit_of (requests f).
Proof.
  induction f; [repeat split; reflexivity|]; cbn [verify out sequence pure statements count accepted requests entries declarations].
  destruct IHf as [N [D V]]; rewrite N,D,V,compare_output,independent_checks,projected_answer.
  simpl; rewrite forallb_app; destruct (forallb bit_of (obligations _)), (forallb bit_of (requests f)); simpl; intuition auto with bool.
Qed.
Lemma rank_file_budget f : rank_total (requests f) <= 2 * words f.
Proof.
  induction f; cbn [words requests rank_total fold_right rank_weight]; [lia|].
  pose proof (product_forest_budget proof 0 blank_bank (declarations f)) as P.
  assert (forall c, proof_nodes c <= length_code c) as M.
  { induction c; cbn [proof_nodes length_code]; lia. }
  specialize (M proof); cbv zeta in P.
  rewrite rank_total_app; lia.
Qed.
Definition literal_weight r := match r with wants_type _ inline_field t => size t
  | check_paths l r => path_cost l + path_cost r | _ => 0 end.
Definition literal_total := fold_right (fun r n => literal_weight r + n) 0.
Lemma literal_app xs ys : literal_total (xs++ys) = literal_total xs + literal_total ys.
Proof. induction xs; simpl; lia. Qed.
Lemma literal_budget c : forall h L G, literal_total (obligations (plan_code c h L G)) <= 2 * length_code c.
Proof.
  induction c; intros h L G; cbn [plan_code]; try match goal with gb : CompactMachine.bank |-
    context[match ?gb ?i with rank _ => _ | _ => _ end] => destruct (gb i) as [r|j|k|o A B]; try destruct o end;
    cbn [obligations literal_total length_code fold_right literal_weight size]; rewrite ?literal_app.
  all: repeat match goal with
    | I : forall _ _ _, _, x : code |- context[plan_code ?c ?h ?l ?g] =>
      let K := fresh in pose proof (I h l g) as K; lazymatch type of K with context[plan_code c h l g] => clear I end
    end.
  all: unfold literal_total in *; unfold path_cost in *; lia.
Qed.
Theorem inline_file_budget f : literal_total (requests f) <= 2 * words f.
Proof.
  induction f; cbn [words requests literal_total fold_right literal_weight]; [lia|].
  rewrite literal_app; pose proof (literal_budget proof 0 blank_bank (declarations f)); lia.
Qed.
