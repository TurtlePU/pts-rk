From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From Equations Require Import Equations.
From PTSrk.PTS Require Import -(notations) Syntax Context.
From PTSrk.ExplicitPTS Require Import Framing RAMInput Projection Paths Judgment TheoremFile
  ClosedTarget MarkedCursor CompactMachine CompactScope CompactRefinement CompactRecords RAMScope.

(** This decoder operates on the input's numeric indices directly. The
    scoped decoder occurs only on the specification side of the proof. *)
Local Notation "'let*' x ':=' a 'in' b" :=
  (match a with Some x => b | None => None end)
  (at level 200, x name, a at level 100, b at level 200).

Fixpoint word_raw n (x : RAMInput.node) : option tree :=
  match x with
  | RAMInput.leaf (rSort r) => Some (rank r)
  | RAMInput.leaf (rVar k) => if k <? n then Some (index k) else None
  | binary rPi a b => let* u := word_raw n a in let* v := word_raw (S n) b in Some (ClosedTarget.node prod_tag u v)
  | binary rLam a b => let* u := word_raw n a in let* v := word_raw (S n) b in Some (ClosedTarget.node lam_tag u v)
  | binary rApp a b => let* u := word_raw n a in let* v := word_raw n b in Some (ClosedTarget.node app_tag u v)
  | _ => None
  end.

Fixpoint word_steps n (x : RAMInput.node) : option (list (nat * tree)) :=
  match x with
  | RAMInput.leaf done => Some nil
  | binary (step k) a b => let* t := word_raw n a in let* ts := word_steps n b in Some ((k,t)::ts)
  | _ => None end.

Definition word_path n (x : RAMInput.node) : option prepared_path :=
  match x with
  | binary Framing.path a b =>
      let* t := word_raw n a in let* ts := word_steps n b in Some (t,ts)
  | _ => None end.

Fixpoint word_code n (x : RAMInput.node) : option CompactMachine.code :=
  match x with
  | RAMInput.leaf (eVar k) => if k <? n then Some (occurrence (index k)) else None
  | RAMInput.leaf (eSort r) => Some (sort_code r)
  | binary ePi a b => let* u := word_code n a in let* v := word_code (S n) b in
      Some (product_code u v)
  | ternary eLam a b c => let* u := word_code n a in let* t := word_raw (S n) b in
      let* v := word_code (S n) c in Some (lambda_code u t v)
  | quaternary eApp a b c d => let* u := word_raw n a in let* t := word_raw (S n) b in
      let* f := word_code n c in let* v := word_code n d in Some (application_code u t f v)
  | quaternary eCast a b c d => let* u := word_code n a in let* t := word_code n b in
      let* p := word_path n c in let* q := word_path n d in Some (cast_code u t p q)
  | _ => None end.


Inductive decls := vacant | add (prev : decls) (a : CompactMachine.code).
Fixpoint word_context (x : RAMInput.node) : option (nat * decls) :=
  match x with
  | RAMInput.leaf cEmpty => Some (0,vacant)
  | binary cExtend a b => let* G := word_context a in
      let* d := word_code (fst G) b in Some (S (fst G),add (snd G) d)
  | _ => None end.
Record query := request { height : nat; declarations : decls; proof : CompactMachine.code; target : tree }.
Definition word_claim x :=
  match x with
  | ternary Framing.judgment a b c => let* G := word_context a in
      let* e := word_code (fst G) b in let* t := word_raw (fst G) c in
      Some (request (fst G) (snd G) e t)
  | _ => None end.

Definition local_index {n} (i : Fin n) := index (number i).
Definition local_steps {n} (xs : list (nat * Term nat n)) :=
  map (fun s => (fst s,prefix_tree (snd s))) xs.
Definition local_path {n} (p : Paths.path n) : prepared_path := (prefix_tree (start p),local_steps (arrows p)).
Fixpoint local_code {n} (e : explicit n) := match e with
  | variable i => occurrence (local_index i) | universe r => sort_code r
  | product d b => product_code (local_code d) (local_code b)
  | abstraction a B b => lambda_code (local_code a) (prefix_tree B) (local_code b)
  | application A B f a => application_code (prefix_tree A) (prefix_tree B) (local_code f) (local_code a)
  | cast t d p => cast_code (local_code t) (local_code d) (local_path (fst p)) (local_path (snd p)) end.
Fixpoint local_decls {n} (D : context n) :=
  match D with empty => vacant | extend G d => add (local_decls G) (local_code d) end.
Definition local_claim q := match q with @sequent n D e T =>
  request n (local_decls D) (local_code e) (prefix_tree T) end.

Lemma index_image n k : option_map (@local_index n) (index_at n k) =
  if k <? n then Some (index k) else None.
Proof.
  destruct (Nat.ltb_spec0 k n) as [H|H].
  - destruct (number_exists n k H) as [i <-]; rewrite index_at_number; reflexivity.
  - destruct (index_at n k) as [i|] eqn:E; [|reflexivity].
    pose proof (number_index_at _ _ _ E); pose proof (index_lt i); lia.
Qed.

Local Ltac commute :=
  repeat match goal with
  | |- context[match ?o with Some _ => _ | None => _ end] =>
    lazymatch o with
    | raw_at _ _ => destruct o
    | steps_at _ _ => destruct o
    | path_at _ _ => destruct o
    | explicit_at _ _ => destruct o
    | context_at _ => destruct o as [[? ?]|]
    end
  end; reflexivity.

Lemma raw_word_exact x : forall n, word_raw n x = option_map prefix_tree (raw_at n x).
Proof.
  induction x; intros n; destruct t; cbn [word_raw raw_at]; try reflexivity.
  - rewrite <- index_image; match goal with |- context[index_at n ?i] => destruct (index_at n i) end; reflexivity.
  - rewrite IHx1,IHx2; commute.
  - rewrite IHx1,IHx2; commute.
  - rewrite IHx1,IHx2; commute.
Qed.
Lemma steps_word_exact x : forall n, word_steps n x = option_map local_steps (steps_at n x).
Proof.
  induction x; intros n; destruct t; cbn [word_steps steps_at]; try reflexivity.
  rewrite raw_word_exact, IHx2; commute.
Qed.
Lemma path_word_exact x n : word_path n x = option_map local_path (path_at n x).
Proof.
  destruct x; destruct t; cbn [word_path path_at]; try reflexivity.
  rewrite raw_word_exact, steps_word_exact; commute.
Qed.
Lemma code_word_exact x : forall n, word_code n x = option_map local_code (explicit_at n x).
Proof.
  induction x; intros n; destruct t; cbn [word_code explicit_at]; try reflexivity.
  - match goal with |- context[index_at n ?i] => pose proof (index_image n i) as H; destruct (index_at n i), (i <? n); inversion H; reflexivity end.
  - rewrite IHx1,IHx2; commute.
  - rewrite IHx1,raw_word_exact,IHx3; commute.
  - rewrite !raw_word_exact,IHx3,IHx4; commute.
  - rewrite IHx1,IHx2,!path_word_exact; commute.
Qed.
Lemma context_word_exact x : word_context x = option_map (fun v =>
  match v with @telescope_of n D => (n,local_decls D) end) (context_at x).
Proof.
  induction x; destruct t; cbn [word_context context_at]; try reflexivity.
  rewrite IHx1; destruct (context_at x1) as [[n D]|]; [|reflexivity].
  cbn [option_map fst snd]; rewrite code_word_exact; commute.
Qed.
Lemma claim_word_exact x : word_claim x = option_map local_claim (claim_at x).
Proof.
  destruct x; destruct t; cbn [word_claim claim_at]; try reflexivity.
  rewrite context_word_exact; destruct (context_at x1) as [[n D]|]; [|reflexivity].
  cbn [option_map fst snd]; rewrite code_word_exact, raw_word_exact; commute.
Qed.
Definition parse_words xs := if framed claim xs then let* x := recover xs in word_claim x else None.
Theorem parse_words_exact xs : parse_words xs = option_map local_claim (decode xs).
Proof. unfold parse_words, decode; destruct (framed claim xs), (recover xs); try reflexivity; apply claim_word_exact. Qed.
