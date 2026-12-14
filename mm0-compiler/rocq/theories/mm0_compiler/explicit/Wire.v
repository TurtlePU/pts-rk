From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.ExplicitPTS Require Import Paths Judgment Demands TheoremFile FileCosts.
From PTSrk.MM0Compiler.Explicit Require Import Sharing.
Import ListNotations.

(** Wire fields for one inline entry. The stock Nat writer supplies the
    byte encoding of a number. The same fields can be read from OCaml. *)
Inductive field := tag (b : nat) | number (n : nat).
Fixpoint index {n} (i : Fin n) : nat :=
  match i with fzero => 0 | fsucc j => S (index j) end.

Fixpoint raw {n} (t : Term nat n) : list field :=
  match t with
  | 𝓤 r => [tag 0; number r]
  | var i => [tag 1; number (index i)]
  | app f a => tag 2 :: raw f ++ raw a
  | lam d b => tag 3 :: raw d ++ raw b
  | Π d b => tag 4 :: raw d ++ raw b
  end.
Fixpoint steps {n} (xs : list (nat * Term nat n)) : list field :=
  match xs with [] => [tag 0] | (m,t)::tl => tag 1 :: number m :: raw t ++ steps tl end.
Definition path_fields {n} (p : path n) := raw (start p) ++ steps (arrows p).
Fixpoint evidence {n} (e : explicit n) : list field :=
  match e with
  | universe r => [tag 0; number r]
  | variable i => [tag 1; number (index i)]
  | product d b => evidence d ++ evidence b ++ [tag 4]
  | abstraction d T b => evidence d ++ evidence b ++ tag 3 :: raw T
  | application A B f x => evidence f ++ evidence x ++ tag 2 :: raw A ++ raw B
  | cast t d (l,r) => evidence t ++ evidence d ++ tag 6 :: path_fields l ++ path_fields r
  end.

(** At depth zero the public projection needs no operator parameter. *)
Definition zero_prop : explicit 3 :=
  application (var (fsucc (fsucc fzero))) (𝓤 0) (variable (fsucc fzero)) (variable fzero).
Definition zero_projection :=
  abstract (universe 0) (abstract family_domain (abstract (variable (fsucc fzero))
    (abstract zero_prop (derive (variable fzero) (shift (erase zero_prop)))))).
Definition witness k := match k with O => zero_projection | S _ => projected k end.
Definition emitted k := entry empty_file (inline (code (witness k))) (result (witness k)).
Definition payload k :=
  number 1 :: evidence (code (witness k)) ++ tag 8 :: raw (result (witness k)).

Theorem emitted_checked k : checked_file (emitted k).
Proof.
  destruct k as [|k]; [|apply public_checked]. split; [exact I|].
  exists (code zero_projection). split; [apply expand_inline|]. cbn; eauto 20.
Qed.

Section Widths.
Variable width : nat -> nat.
Hypothesis width_bound : forall n, width n <= 16.
Definition size := fold_right (fun f n => match f with tag _ => 1 | number x => width x end + n) 0.
Lemma size_app l r : size (l ++ r) = size l + size r.
Proof. induction l; cbn [size fold_right List.app]; lia. Qed.

Lemma raw_bound {n} (t : Term nat n) : size (raw t) <= 17 * tokens t.
Proof.
  induction t; cbn [raw tokens size fold_right]; rewrite ?size_app;
  try specialize (width_bound (index f)); try specialize (width_bound l); lia.
Qed.
Lemma steps_bound {n} (xs : list (nat * Term nat n)) : size (steps xs) <= 17 * tail_words xs.
Proof.
  induction xs as [|[m t] tl IH]; cbn [steps tail_words size fold_right]; [lia|].
  rewrite size_app. pose proof (raw_bound t). specialize (width_bound m); lia.
Qed.
Lemma path_bound {n} (p : path n) : size (path_fields p) <= 17 * path_words p.
Proof. unfold path_fields, path_words; rewrite size_app. pose proof (raw_bound (start p)).
  pose proof (steps_bound (arrows p)); lia. Qed.
Lemma evidence_bound {n} (e : explicit n) : size (evidence e) <= 17 * words e.
Proof.
  induction e as [n i|n r|n d D b B|n d D t b B|n a b f F x X|n t T d D [l r]];
    cbn [evidence words]; rewrite ?size_app; cbn [size fold_right]; rewrite ?size_app.
  - specialize (width_bound (index i)); lia.
  - specialize (width_bound r); lia.
  - lia.
  - pose proof (raw_bound t); lia.
  - pose proof (raw_bound a); pose proof (raw_bound b); lia.
  - pose proof (path_bound l); pose proof (path_bound r); lia.
Qed.

(** The header is 36 octets. This includes the entry count, postfix proof,
    ordinary annotations, terminator and independently reconstructed statement. *)
Theorem emitted_bytes k :
  36 + size (payload k) <= 36 + 17 * (256*(k+1)) /\
  size (raw (result (witness k))) <= 17 * (64*(k+1)).
Proof.
  pose proof (evidence_bound (code (witness k))) as E.
  pose proof (raw_bound (result (witness k))) as R.
  assert (W : file_words (emitted k) <= 256 * (k+1) /\
    longest (signature (emitted k)) <= 64 * (k+1)).
  { destruct k; [split; vm_compute; lia | apply public_sizes]. }
  cbn [emitted file_words signature longest] in W. rewrite inline_size in W.
  pose proof (Nat.le_max_r 1 (tokens (result (witness k)))).
  cbn [payload size fold_right]. rewrite size_app. cbn [size fold_right].
  specialize (width_bound 1); lia.
Qed.
End Widths.

(** Every literal Π in a theory telescope costs at least two tokens.
    This lower bound applies even with perfect proof and argument sharing. *)
Fixpoint products {n} (t : Term nat n) : nat :=
  match t with Π _ b => S (products b) | _ => 0 end.
Theorem telescope_lower_bound {n} (T : Term nat n) : 2 * products T + 1 <= tokens T.
Proof.
  induction T; cbn [products tokens]; lia.
Qed.

Fixpoint leading_lambdas {n} (e : explicit n) : nat :=
  match e with abstraction _ _ b => S (leading_lambdas b) | _ => 0 end.
Lemma products_required {n} (e : explicit n) : forall G T,
  checks e G T -> leading_lambdas e <= products T.
Proof.
  induction e; cbn [leading_lambdas]; intros G T H; try lia.
  destruct H as [_ [B ->]]. cbn [products]. specialize (IHe2 _ _ B); lia.
Qed.
Theorem literal_lambda_cost {n} (e : explicit n) : forall G T,
  checks e G T -> leading_lambdas e * leading_lambdas e <= words e.
Proof.
  induction e; cbn [leading_lambdas]; intros G T H; try lia.
  destruct H as [_ [B ->]]. specialize (IHe2 _ _ B).
  pose proof (products_required _ _ _ B). pose proof (telescope_lower_bound t).
  cbn [words]; nia.
Qed.

Print Assumptions emitted_checked.
Print Assumptions emitted_bytes.
Print Assumptions telescope_lower_bound.
Print Assumptions literal_lambda_cost.
