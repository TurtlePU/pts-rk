From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.PTS Require Import -(notations) Syntax.
From PTSrk.ExplicitPTS Require Import Paths Judgment TheoremFile Checker ClosedTarget Projection MarkedCursor CompactViews
  CompactMachine CompactRecords WordBounds Framing RAMInput RAMScope RAMCode RAMFront RAMTree.

Definition run_records xs : measured bool := sequence (prepared xs)
  (fun parsed => match parsed with Some q => decide q | None => pure false end).

Fixpoint decl_words D := match D with vacant => 1 | add G d => S (decl_words G + length_code d) end.
Definition query_words q := 1 + decl_words (declarations q) + length_code (proof q) + size (target q).
Lemma raw_size {n} (t : Term nat n) : nodes (RAMScope.raw_node t) = size (prefix_tree t).
Proof. induction t; cbn [RAMScope.raw_node nodes prefix_tree size]; congruence. Qed.
Lemma steps_size {n} (xs : list (nat * Term nat n)) : nodes (steps_node xs) = work_arrows (local_steps xs).
Proof. induction xs as [|[p t] xs IH]; cbn [steps_node nodes work_arrows local_steps map fold_right fst snd] in *; rewrite ?raw_size,?IH; reflexivity. Qed.
Lemma path_size {n} (p : Paths.path n) : nodes (path_node p) = S (path_cost (local_path p)).
Proof. destruct p; unfold path_node, local_path, path_cost; cbn [nodes fst snd]; rewrite raw_size,steps_size; reflexivity. Qed.
Lemma code_size {n} (e : explicit n) : length_code (local_code e) <= nodes (explicit_node e).
Proof. induction e; cbn [local_code length_code explicit_node nodes]; rewrite ?raw_size, ?path_size; lia. Qed.
Lemma decl_size {n} (D : context n) : decl_words (local_decls D) <= nodes (context_node D).
Proof. induction D; cbn [decl_words local_decls context_node nodes]; [lia|pose proof (code_size e); lia]. Qed.
Lemma query_size q : query_words (local_claim q) <= nodes (claim_node q).
Proof. destruct q; unfold query_words; cbn [local_claim claim_node nodes declarations proof target]; rewrite raw_size;
  pose proof (decl_size c); pose proof (code_size e); lia. Qed.
Lemma parsed_size xs q : RAMScope.decode xs = Some q -> query_words (local_claim q) <= length xs.
Proof.
  intro H; apply RAMScope.decode_exact in H as [_ E]; apply (f_equal (@length _)) in E.
  rewrite length_map, spelled_length in E; cbn [length] in E; pose proof (query_size q); lia.
Qed.
Lemma no_globals {n} (e : explicit n) : citation_work blank_bank (local_code e) = 0 /\
  largest_read blank_bank (local_code e) = 0.
Proof. induction e; cbn [local_code citation_work largest_read]; intuition lia. Qed.
Lemma proof_bounds {n} (e : explicit n) h L :
  let r := execute (local_code e) h L blank_bank in
  visits r <= 8 * length_code (local_code e) /\ scratch r <= 8 * length_code (local_code e) /\
  retained r <= 4 * length_code (local_code e).
Proof.
  pose proof (execution_bounds (local_code e) h L blank_bank); pose proof (no_globals e).
  pose proof (code_retained (local_code e) h L blank_bank); intuition lia.
Qed.
Lemma decl_bounds {n} (D : context n) :
  let r := build_scope (local_decls D) in visits r <= 8 * decl_words (local_decls D) /\
  scratch r <= 8 * decl_words (local_decls D) /\ retained r <= 4 * decl_words (local_decls D).
Proof.
  induction D as [|n D IH d]; cbn [build_scope local_decls decl_words sequence pure visits scratch retained]; [lia|].
  pose proof (proof_bounds d (depth (out (build_scope (local_decls D)))) (bindings (out (build_scope (local_decls D))))) as R. cbn zeta in R, IH; lia.
Qed.
Lemma query_bounds q : let r := decide (local_claim q) in
  visits r <= 8 * query_words (local_claim q) /\ scratch r <= 8 * query_words (local_claim q) /\
  retained r <= 4 * query_words (local_claim q).
Proof.
  destruct q as [n D e T]; pose proof (decl_bounds D); pose proof (proof_bounds e
    (depth (out (build_scope (local_decls D)))) (bindings (out (build_scope (local_decls D))))) as R.
  set (v := inferred (out (execute (local_code e) (depth (out (build_scope (local_decls D))))
    (bindings (out (build_scope (local_decls D)))) blank_bank))).
  pose proof (compare_resources v (prefix_tree T)); pose proof (comparison_releases v (prefix_tree T)).
  unfold decide,query_words; cbn [local_claim declarations proof target sequence pure visits scratch retained];
    fold v; cbn zeta in *; lia.
Qed.

(** The input is an arbitrary array of fixed-size framing records. One
    dispatch reads a bounded number of word fields, follows or installs a
    bounded number of pointers, and performs word arithmetic. The live
    bound includes retained allocations and the peak scratch stack. *)
Theorem tree_verification xs :
  (out (run_records xs) = true <-> exists n (D : context n) e T,
    RAMScope.represents xs (sequent D e T) /\ Judgment.judgment D e T) /\
  visits (run_records xs) <= 14*S (length xs) /\ live_words (run_records xs) <= 30*S (length xs).
Proof.
  pose proof (prepare_exact xs) as [V [W [B S]]].
  unfold run_records, live_words, sequence; rewrite V,parse_words_exact.
  destruct (RAMScope.decode xs) as [[n D e T]|] eqn:E.
  - pose proof (query_bounds (sequent D e T)) as K; pose proof (parsed_size _ _ E) as L.
    cbn zeta in K; cbn [option_map visits out scratch retained]; split; [|lia].
    rewrite decision_exact, verify_spec; split.
    + intro J; exists n,D,e,T; split; [now apply decode_exact|exact J].
    + intros [m [G [u [U [P J]]]]]; apply decode_exact in P; rewrite E in P.
      apply (f_equal (fun q => match q with Some (sequent A b B) => Judgment.judgment A b B | None => False end)) in P.
      cbn in P.
      now rewrite P.
  - cbn [option_map pure out scratch retained visits]; split; [|lia].
    split; [discriminate|]; intros [m [G [u [U [P _]]]]]; apply decode_exact in P; congruence.
Qed.
