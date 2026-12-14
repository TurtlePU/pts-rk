From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals BorrowedCursor MarkedCursor CompactViews.

(** Input fields are pointers. A raw variable is an index or a symbol.
    Local slots and global statement slots are separate RAM arrays. *)
Inductive code :=
| occurrence (name : tree) | sort_code (rank : nat)
| product_code (a b : code) | lambda_code (a : code) (B : tree) (b : code)
| application_code (A B : tree) (f a : code)
| cast_code (t d : code) (l r : prepared_path)
| use_code (id : nat) (a : code).
Definition bank := nat -> tree.
Definition blank_bank : bank := fun _ => rank 0.
Definition store (m : bank) at_ v : bank := fun i => if i =? at_ then v else m i.

(** The meter counts fixed-arity pointer operations by blocks. A dispatch
    block reads at most four input fields, performs constant-size word
    arithmetic and constructs at most two tree nodes. Comparisons and path
    traversals have their own counters. The scratch field takes a maximum
    across consecutive calls; the returned erasures and stack frames are
    accounted for separately by the number of input constructors. *)
Record measured (A : Type) := Meter { out : A; visits : nat; scratch : nat; retained : nat }.
Arguments Meter {_} _ _ _ _.
Definition Count {A} (x : A) time temporary := Meter x time temporary 0.
Arguments retained {_} _.
Arguments out {_} _.
Arguments visits {_} _.
Arguments scratch {_} _.
Definition pure {A} (x : A) := Meter x 1 1 1.
Definition sequence {A B} (x : measured A) (f : A -> measured B) :=
  let y := f (out x) in Meter (out y) (visits x + visits y) (Nat.max (scratch x) (scratch y)) (retained x + retained y).
Local Notation "'withv' x ':=' a 'in' b" := (sequence a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).
Definition compare (v : option borrowed) target := match v with None => pure false | Some q =>
  let '(ok,k) := compare_jobs (source_job q :: nil) target in Count ok (S k) (S k) end.
Definition path_compare l r := let '(ok,k) := check_paths l r in Count ok (S k) (S k).
Definition read_occ h (L G : bank) nm := match nm with
  | index k => if k <? h then Some (displaced (S k) (L (h-S k))) else None
  | symbol i => Some (displaced h (G i)) | _ => None end.

Fixpoint execute c (h : nat) (L G : bank) : measured result := match c with
  | occurrence nm => pure (Result nm (read_occ h L G nm))
  | sort_code i => pure (Result (rank i) (Some (plain (rank 0))))
  | product_code a b => withv x := execute a h L G in
    withv y := execute b (S h) (store L h (erased x)) G in
    pure (Result (node prod_tag (erased x) (erased y)) (combine_product x y))
  | lambda_code a B b => withv x := execute a h L G in
    withv y := execute b (S h) (store L h (erased x)) G in withv ok := compare (inferred y) B in
    pure (Result (node lam_tag (erased x) (erased y)) (match demand_rank (inferred x) with
    | Some _ => if ok then Some (plain (node prod_tag (erased x) B)) else None | None => None end))
  | application_code A B f a => withv x := execute f h L G in withv y := execute a h L G in
    withv good_f := compare (inferred x) (node prod_tag A B) in withv good_a := compare (inferred y) A in
    pure (Result (node app_tag (erased x) (erased y))
      (if good_f && good_a then Some (beta B (erased y)) else None))
  | cast_code t d l r => withv x := execute t h L G in withv y := execute d h L G in
    withv good_t := compare (inferred x) (fst l) in withv good_d := compare (Some (plain (erased y))) (fst r) in
    withv paths := path_compare l r in
    pure (Result (erased x) (match demand_rank (inferred y) with Some _ =>
      if good_t && good_d && paths then Some (plain (erased y)) else None | None => None end))
  | use_code i a => withv x := execute a h L G in
    let body := node app_tag (symbol i) (erased x) in
    match G i with node prod_tag A B => withv ok := compare (inferred x) A in
      pure (Result body (if ok then Some (beta B (erased x)) else None))
    | _ => pure (Result body None) end end.

Lemma compare_output v t : out (compare v t) = demand_value v t.
Proof. destruct v as [q|]; [unfold compare, demand_value, compare_view; destruct (compare_jobs _ _)|]; reflexivity. Qed.
Lemma compare_resources v t : visits (compare v t) <= S (size t) /\ scratch (compare v t) <= S (size t).
Proof.
  destruct v as [q|]; [|simpl;lia]; pose proof (proj2 (borrowed_comparison q t)) as K.
  unfold compare; destruct (compare_jobs _ _) as [ok k]; simpl in *; lia.
Qed.
Lemma path_resources l r : visits (path_compare l r) <= 2+3*(path_cost l+path_cost r) /\
  scratch (path_compare l r) <= 2+3*(path_cost l+path_cost r).
Proof. pose proof (paths_work l r); unfold path_compare; destruct (check_paths l r); simpl in *; lia. Qed.

Fixpoint length_code c := S (match c with
  | occurrence _ | sort_code _ => 0
  | product_code a b => length_code a + length_code b
  | lambda_code a B b => length_code a + size B + length_code b
  | application_code A B f a => size A + size B + length_code f + length_code a
  | cast_code t d l r => length_code t + length_code d + path_cost l + path_cost r
  | use_code _ a => length_code a end).
Fixpoint citation_work (G : bank) c := match c with
  | occurrence _ | sort_code _ => 0
  | product_code a b | lambda_code a _ b | application_code _ _ a b | cast_code a b _ _ =>
      citation_work G a + citation_work G b
  | use_code i a => size (G i) + citation_work G a end.
Fixpoint largest_read (G : bank) c := match c with
  | occurrence _ | sort_code _ => 0
  | product_code a b | lambda_code a _ b | application_code _ _ a b | cast_code a b _ _ =>
      Nat.max (largest_read G a) (largest_read G b)
  | use_code i a => Nat.max (size (G i)) (largest_read G a) end.

Theorem execution_bounds c : forall h L G,
  visits (execute c h L G) <= 8 * length_code c + citation_work G c /\
  scratch (execute c h L G) <= 8 * length_code c + largest_read G c.
Proof.
  induction c; intros h L G; cbn [execute length_code citation_work largest_read sequence pure visits scratch].
  all: repeat match goal with
    | |- context[visits (execute ?c ?h ?l ?g)] =>
      match goal with H : forall _ _ _, _ |- _ => let K := fresh in pose proof (H h l g) as K; lazymatch type of K with context[execute c h l g] => clear H end end
    end.
  all: repeat match goal with
    | |- context[visits (compare ?v ?t)] =>
      let H := fresh in pose proof (compare_resources v t) as H;
      destruct (compare v t); cbn [visits scratch] in *
    | |- context[visits (path_compare ?l ?r)] =>
      let H := fresh in pose proof (path_resources l r) as H;
      destruct (path_compare l r); cbn [visits scratch] in *
    end.
  all: try solve [cbn [size] in *; unfold path_cost in *; lia].
  destruct (G id) as [r|j|k|o A B] eqn:E; try destruct o; cbn [size visits scratch pure sequence] in *; try lia.
  pose proof (compare_resources (inferred (out (execute c h L G))) A); lia.
Qed.

Inductive library := empty_lib | next_entry (prev : library) (proof : code) (statement : tree).
Fixpoint words f := match f with empty_lib => 1 | next_entry p c T => S (words p+length_code c+size T) end.
Record state := FileState { count : nat; statements : bank; accepted : bool }.
Fixpoint verify f := match f with
  | empty_lib => pure (FileState 0 blank_bank true)
  | next_entry prev c T => withv prev := verify prev in
    withv e := execute c 0 blank_bank (statements prev) in withv ok := compare (inferred e) T in
    pure (FileState (S (count prev)) (store (statements prev) (count prev) T) (accepted prev && ok)) end.
Fixpoint all_citations f := match f with empty_lib => 0 | next_entry p c _ =>
  all_citations p + citation_work (statements (out (verify p))) c end.
Fixpoint longest f := match f with empty_lib => 1 | next_entry p _ T => Nat.max (longest p) (size T) end.
Lemma table_longest f : forall i, size (statements (out (verify f)) i) <= longest f.
Proof.
  induction f; intros i; [reflexivity|]; cbn [verify out sequence pure statements longest]; unfold store.
  destruct (_ =? _); [apply Nat.le_max_r|eapply Nat.le_trans; [apply IHf|apply Nat.le_max_l]].
Qed.
Lemma bounded_reads c : forall m G, (forall i, size (G i) <= m) ->
  largest_read G c <= m /\ citation_work G c <= m * length_code c.
Proof. induction c; intros m G bound; cbn [length_code largest_read citation_work];
  try pose proof (bound id); try specialize (IHc m G); try specialize (IHc1 m G); try specialize (IHc2 m G);
  first [intuition nia | idtac].
Qed.
Lemma longest_file f : longest f <= words f.
Proof. induction f; simpl; lia. Qed.
Theorem file_bounds f : visits (verify f) <= 8 * words f + all_citations f /\
  scratch (verify f) <= 8 * words f /\ all_citations f <= longest f * words f.
Proof.
  induction f as [|p IH c T]; [simpl;lia|].
  pose proof (execution_bounds c 0 blank_bank (statements (out (verify p)))) as C.
  pose proof (bounded_reads c _ _ (table_longest p)) as R.
  pose proof (compare_resources (inferred (out (execute c 0 blank_bank (statements (out (verify p)))))) T).
  pose proof (longest_file p); cbn [verify words all_citations longest sequence visits scratch pure]; nia.
Qed.

(** Each returning constructor allocates one fixed-size block containing
    its continuation slot, result descriptor, erasure nodes and optional
    scope entry. Comparisons return a bit in a register and release their
    traversal stacks. The retained count even keeps dead syntax blocks
    until end-of-file. *)
Lemma comparison_releases v t : retained (compare v t) <= 1.
Proof. destruct v; unfold compare; try destruct (compare_jobs _ _); simpl; lia. Qed.
Lemma paths_release l r : retained (path_compare l r) = 0.
Proof. unfold path_compare; destruct (check_paths _ _); reflexivity. Qed.
Lemma code_retained c : forall h L G, retained (execute c h L G) <= 4 * length_code c.
Proof.
  induction c; intros h L G; cbn [execute sequence pure retained length_code]; try rewrite paths_release.
  all: repeat match goal with
    | |- context[retained (execute ?c ?h ?l ?g)] =>
      match goal with H : forall _ _ _, _ |- _ => let K := fresh in pose proof (H h l g) as K;
        lazymatch type of K with context[execute c h l g] => clear H end end
    end.
  all: repeat match goal with
    | |- context[retained (compare ?v ?t)] => let H := fresh in pose proof (comparison_releases v t) as H;
      destruct (compare v t); cbn [retained] in *
    end; try lia.
  destruct (G id) as [r|j|k|o A B]; try destruct o; cbn [retained pure sequence]; try lia.
  pose proof (comparison_releases (inferred (out (execute c h L G))) A); lia.
Qed.
Lemma file_retained f : retained (verify f) <= 4 * words f.
Proof.
  induction f; cbn [verify words sequence retained pure]; try lia.
  pose proof (code_retained proof 0 blank_bank (statements (out (verify f)))).
  pose proof (comparison_releases (inferred (out (execute proof 0 blank_bank (statements (out (verify f)))))) statement); lia.
Qed.
