From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From Equations Require Import Equations.
From PTSrk.PTS Require Import -(notations) Syntax Context.
From PTSrk.ExplicitPTS Require Import Paths Judgment TheoremFile Checker ClosedTarget Projection GlobalNames
  MarkedCursor CompactViews CompactMachine CompactScope CompactRefinement RAMScope RAMCode.

Definition absent {n} (i : Fin 0) : Fin n := match i with end.
Lemma extend_index n (i : Fin (S n)) : extend_names (@local_index n) i = local_index i.
Proof. dependent elimination i as [fzero|fsucc i]; cbn [extend_names local_index number fin_match eq_rect lift]; try reflexivity; destruct (Nat.ltb_spec0 (number i) 0); [lia|]; unfold local_index; simpl; f_equal; lia. Qed.
Lemma path_local {n} (p : Paths.path n) : named_path local_index p = local_path p.
Proof.
  unfold named_path, local_path, local_steps; f_equal; [symmetry; apply prefix_project|].
  apply map_ext; intros [k t]; cbn; f_equal; symmetry; apply prefix_project.
Qed.
Lemma encode_inline {n} (e : explicit n) :
  encode (@inline 0 n e) local_index = local_code e.
Proof.
  induction e; cbn [inline encode local_code]; rewrite ?IHe1, ?IHe2, ?path_local;
    repeat match goal with
    | |- context[encode ?c (extend_names local_index)] =>
        rewrite (encode_ext c _ local_index (extend_index _))
    | |- context[project ?B (extend_names local_index)] =>
        rewrite (project_ext B _ local_index (extend_index _))
    end; rewrite ?IHe2; try reflexivity;
    repeat f_equal; symmetry; apply prefix_project.
Qed.

Definition local_table : forall n, context n -> table n :=
  fix go n D := match D with
  | empty => empty_table
  | @extend m G d => push_local m (go m G) (prefix_tree (erase d)) end.
Arguments local_table {_} _.
Lemma local_scope_info {n} (D : context n) :
  CompactViews.represents n (local_table D) (erase_context D) /\
  forall i, names n (local_table D) i = local_index i.
Proof.
  induction D as [|n D [R E] d].
  - split; [apply invariant_scope, empty_invariant | intros i; inversion i].
  - cbn [local_table erase_context].
    assert (V : project (erase d) (names n (local_table D)) = prefix_tree (erase d)).
    { rewrite prefix_project; apply project_ext, E. }
    split; [rewrite <- V; now apply local_scope|].
    intros i; rewrite (local_names _ _ _ _ R), <- extend_index.
    dependent elimination i; unfold extend_names; cbn [fin_match eq_rect]; congruence.
Qed.

Lemma term_execution {n} (D : context n) (e : explicit n) L :
  banks_match n (local_table D) L blank_bank ->
  let r := out (execute (local_code e) n L blank_bank) in
  erased r = prefix_tree (erase e) /\ typed_answer r e (erase_context D) (names n (local_table D)).
Proof.
  intros K; destruct (local_scope_info D) as [R E].
  assert (F : names_faithful (@local_index n)).
  { split; [intro i; left; exists (number i); reflexivity|].
    intros i j H; apply number_injective; now injection H. }
  assert (A : out (execute (local_code e) n L blank_bank) = run (@inline 0 n e) n (local_table D) empty_table).
  { rewrite <- encode_inline; apply execute_encoded; [exact F|intro i; symmetry; apply E|exact K|intro i; inversion i]. }
  rewrite A; split.
  - rewrite (run_erase _ _ _ _ (@absent n) _ R (invariant_rigid _ _ empty_invariant) ltac:(intro i; inversion i)).
    rewrite <- (expand_erase _ _ _ _ (expand_inline ε e (@absent n))), prefix_project; apply project_ext, E.
  - eapply run_success with (K:=ε) (env:=@absent n); auto using expand_inline.
    all: intros i; inversion i.
Qed.

Record scope_state := scope { depth : nat; bindings : bank; healthy : bool }.
Fixpoint build_scope ds : measured scope_state := match ds with
  | vacant => pure (scope 0 blank_bank true)
  | add G d => sequence (build_scope G) (fun s =>
      sequence (execute d (depth s) (bindings s) blank_bank) (fun a =>
        pure (scope (S (depth s)) (store (bindings s) (depth s) (erased a))
          (healthy s && match demand_rank (inferred a) with Some _ => true | None => false end)))) end.
Definition decide (q : query) := sequence (build_scope (declarations q)) (fun s =>
  sequence (execute (proof q) (depth s) (bindings s) blank_bank) (fun a =>
  sequence (compare (inferred a) (target q)) (fun ok => pure (healthy s && ok)))).

Lemma scope_execution {n} (D : context n) :
  let s := out (build_scope (local_decls D)) in depth s = n /\ healthy s = context_ok D /\
    banks_match n (local_table D) (bindings s) blank_bank.
Proof.
  induction D as [|n D [N [W K]] d]; cbn [local_decls context_ok local_table build_scope sequence pure out depth healthy bindings].
  - split; [reflexivity|split; [reflexivity|intros i; inversion i]].
  - rewrite N, W; destruct (term_execution D d _ K) as [U V].
    rewrite U, (answer_rank _ _ _ _ (proj1 (proj1 (local_scope_info D))) V).
    split; [reflexivity|split; [|now apply banks_push]].
    unfold as_sort, is_sort; destruct (infer d (erase_context D)) as [t|]; [destruct t|]; reflexivity.
Qed.
Theorem decision_exact {n} (D : context n) e T :
  out (decide (local_claim (sequent D e T))) = Checker.verify D e T.
Proof.
  unfold decide, verify; cbn [local_claim declarations proof target sequence out pure].
  destruct (scope_execution D) as [N [W K]]; rewrite N,W, compare_output.
  destruct (term_execution D e _ K) as [_ V]; destruct (local_scope_info D) as [R E].
  replace (prefix_tree T) with (project T (names n (local_table D))) by
    (rewrite prefix_project; apply project_ext; auto).
  now rewrite (answer_literal _ _ _ _ T (proj1 R) V).
Qed.
