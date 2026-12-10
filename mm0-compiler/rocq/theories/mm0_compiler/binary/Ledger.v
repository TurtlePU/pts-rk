From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat micromega.Lia.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Import Raw Symbols Machine Unification Arena.
From PTSrk.MM0Compiler.Binary Require Emit Intern Checked Numbering RawRules.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms.

(** One entry per executed ThmSave. Its source ID and its machine row number
    can differ. The pointer names the original, unconverted conclusion. *)
Record row := Row { source:nat; call:Ground.call; answer:Atom; spelling:term; pointer:nat; slot:nat }.
Definition src_head cs i := match nth_error cs i with None=>None | Some c=>
  option_map (fun r=>instantiate (map Emit.raw_expr (Ground.actuals c)) (result r))
    (nth_error RawRules.rules (Ground.rule_id c)) end.
Definition calls := map call.
Definition answers := map answer.
Definition order (b:list row) := map source (rev b).
Definition entries := map (fun r=>(source r,slot r)).
Definition cell (b:list row) i r := nth_error (rev b) i=Some r.
Definition found b i j a := exists r, cell b j r /\ source r=i /\ answer r=a.

Inductive history (cs:list Ground.call) : list row -> Prop :=
| start : history cs []
| add r b old : history cs b -> ~In (source r) (order b) ->
    nth_error cs (source r)=Some old -> Numbering.original_call (order b) (call r)=Some old ->
    Ground.step (length b) (answers b) (call r)=Some (answer r) -> history cs (r::b).

Record valid cs s w b : Prop := {
  memory : coherent s w;
  indices : Emit.proofs s=entries b;
  trace : history cs b;
  stored : forall j r, cell b j r -> nth_error (slots w) (slot r)=Some (proof j (pointer r)) /\
    at_key w (spelling r) (pointer r) /\ src_head cs (source r)=Some (spelling r) /\
    meaning_of (spelling r)=Some (judgment (answer r))
}.
(** Recursive visits add only strictly earlier source IDs. This keeps the
    pending parent fresh even when two children share a premise. *)
Definition growth n (b d:list row) := exists more, d=more++b /\ Forall (fun r=>source r<n) more.
Lemma fixed n b : growth n b b.
Proof. exists []; auto. Qed.
Lemma widen n m b d : n<=m -> growth n b d -> growth m b d.
Proof. intros L [xs [-> H]]; exists xs; split; auto; induction H; constructor; auto; lia. Qed.
Lemma later n a b c : growth n a b -> growth n b c -> growth n a c.
Proof. intros [xs [-> X]] [ys [-> Y]]; exists (ys++xs); rewrite app_assoc; split; auto; now apply Forall_app. Qed.
Lemma cell_grow n b d j r : growth n b d -> cell b j r -> cell d j r.
Proof. intros [xs [-> _]]; unfold cell; rewrite rev_app_distr; apply nth_grow. Qed.
Lemma found_grow n b d i j a : growth n b d -> found b i j a -> found d i j a.
Proof. intros G [r [K [S A]]]; exists r; split; [exact (cell_grow _ _ _ _ _ G K)|auto]. Qed.
Lemma lookup_none b i : Emit.lookup Nat.eqb i (entries b)=None <-> ~In i (order b).
Proof. unfold order,entries; rewrite map_rev,<-in_rev. induction b as [|r b IH]; cbn; [tauto|].
  destruct (Nat.eqb i (source r)) eqn:E; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; intuition congruence.
Qed.
Lemma after_children b d i : growth i b d -> ~In i (order b) -> ~In i (order d).
Proof. intros [xs [-> X]] B; unfold order; rewrite rev_app_distr,map_app,in_app_iff; intros [F|F]; auto.
  rewrite map_rev,<-in_rev in F; apply in_map_iff in F as [r [E R]].
  apply Forall_forall with (x:=r) in X; auto; lia.
Qed.
Lemma lookup_some b i k : Emit.lookup Nat.eqb i (entries b)=Some k ->
  exists j r, cell b j r /\ source r=i /\ slot r=k.
Proof. induction b as [|r b IH]; [discriminate|]. cbn [entries map Emit.lookup]; fold (entries b).
  destruct (Nat.eqb i (source r)) eqn:E.
  - intros [= <-]; apply Nat.eqb_eq in E. exists (length (rev b)),r; split; [apply Intern.last_index|auto].
  - intro A; destruct (IH A) as [j [v [J T]]]. exists j,v; split; auto; now apply nth_grow.
Qed.

Lemma transport cs s t w z b : valid cs s w b -> coherent t z -> extends w z ->
  Emit.proofs t=Emit.proofs s -> valid cs t z b.
Proof. intros V C G P; constructor; auto; [rewrite P; apply (indices _ _ _ _ V)|apply (trace _ _ _ _ V)|].
  intros j r K; destruct (stored _ _ _ _ V j r K) as [H [A T]].
  destruct G as [ks [ns [hp [K' [N' H']]]]]; rewrite H'; split; [now apply nth_grow|].
  split; auto; unfold at_key in *; rewrite K'; now apply nth_grow.
Qed.

Definition save i id s := Emit.Script ((21%N,N.of_nat id)::Emit.reversed s)
  (S (Emit.next_slot s)) (Emit.terms s) ((i,Emit.next_slot s)::Emit.proofs s).
Definition push w i p := Arena (keys w) (pool w) (slots w++[proof i p]).
Lemma push_ext w i p : extends w (push w i p).
Proof. exists [],[],[proof i p]; cbn; now rewrite !app_nil_r. Qed.
Lemma saved s w src id j p : coherent s w -> coherent (save src id s) (push w j p).
Proof. intro C; constructor; cbn [save push Emit.terms Emit.next_slot keys slots pool];
  try apply (unique_keys _ _ C); try apply (same_count _ _ C); try apply (indexed _ _ C);
  try apply (physical _ _ C).
  - rewrite (heap_count _ _ C),length_app; cbn; lia.
  - intros t k K; destruct (cached _ _ C _ _ K) as [ptr [P H]]; exists ptr; split; auto using nth_grow.
Qed.

Lemma install cs s w b i id c a t p old :
  valid cs s w b -> ~In i (order b) -> nth_error cs i=Some old ->
  Numbering.original_call (order b) c=Some old ->
  Ground.step (length b) (answers b) c=Some a ->
  at_key w t p -> src_head cs i=Some t -> meaning_of t=Some (judgment a) ->
  valid cs (save i id s) (push w (length b) p) (Row i c a t p (Emit.next_slot s)::b).
Proof. intros V F O M S K T A. constructor.
  - apply saved; exact (memory _ _ _ _ V).
  - cbn [save entries Emit.proofs map]; now rewrite (indices _ _ _ _ V).
  - econstructor; [exact (trace _ _ _ _ V)|exact F|exact O|exact M|exact S].
  - intros j r Q; apply Intern.appended in Q as [Q|[-> ->]].
    + destruct (stored _ _ _ _ V _ _ Q) as [H B]; split; [now apply nth_grow|exact B].
    + cbn [slot pointer spelling source answer push slots]; rewrite length_rev.
      rewrite (heap_count _ _ (memory _ _ _ _ V)); split; [apply Intern.last_index|auto].
Qed.

Lemma last_found b i c a t p k : found (Row i c a t p k::b) i (length b) a.
Proof. eexists; split; [unfold cell; cbn [rev]; rewrite <-(length_rev b) at 1; apply Intern.last_index|auto]. Qed.
Lemma found_order b i j a : found b i j a -> nth_error (order b) j=Some i.
Proof. intros [r [K [<- _]]]; unfold order; now rewrite nth_error_map,K. Qed.
Lemma found_answer b i j a : found b i j a -> Ground.row_at (length b) (answers b) j=Some a.
Proof. intros [r [K [_ <-]]]; unfold answers; rewrite <- (rev_involutive b) at 1 2.
  change (Ground.row_at (length (rev (rev b))) (map answer (rev (rev b))) j=Some (answer r)).
  rewrite length_rev,map_rev, <-(length_map answer (rev b)),Ground.row_at_numbering,nth_error_map,K; reflexivity.
Qed.
