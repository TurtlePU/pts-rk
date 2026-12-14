From Stdlib Require Import Arith.PeanoNat List Lia.
From Equations Require Import Equations.
From PTSrk.PTS Require Import Syntax Context.
From PTSrk.ExplicitPTS Require Import Paths Judgment TheoremFile Demands.

Lemma rename_tokens {m} (t : Term nat m) : forall n (f : Fin m -> Fin n),
  tokens (rename f t) = tokens t.
Proof. induction t; simpl; intros; rewrite ?IHt1, ?IHt2; reflexivity. Qed.

Fixpoint longest {g} (G : Ctx nat g) :=
  match G with ε => 1 | G & t => Nat.max (longest G) (tokens t) end.
Lemma lookup_bound {g} (G : Ctx nat g) : forall i, tokens (G !! i) <= longest G.
Proof.
  induction G; intros i; dependent elimination i; simpl; unfold shift;
    rewrite rename_tokens; [apply Nat.le_max_r | eapply Nat.le_trans; [apply IHG | apply Nat.le_max_l]].
Qed.

(** The charge is the sum of the actual cited statement lengths, once
    for each abbreviation. It includes a charge for an invalid product
    reference too. Other fields are literal words of the compact file. *)
Fixpoint inline_words {g n} (c : compact g n) : nat :=
  S (match c with
  | atom _ _ | sort _ _ => 0
  | pi _ a b => inline_words a + inline_words b
  | lambda _ a B b => inline_words a + tokens B + inline_words b
  | apply_term _ A B f a => tokens A + tokens B + inline_words f + inline_words a
  | convert _ t d (l,r) => inline_words t + inline_words d + path_words l + path_words r
  | use_theorem _ _ a => inline_words a end).

Fixpoint charges {g n} (G : Ctx nat g) (c : compact g n) : nat :=
  match c with
  | atom _ _ | sort _ _ => 0
  | pi _ a b | lambda _ a _ b => charges G a + charges G b
  | apply_term _ _ _ a b | convert _ a b _ => charges G a + charges G b
  | use_theorem _ i a => tokens (G !! i) + charges G a end.

Lemma expanded_words {g n} G (c : compact g n) : forall env e,
  expand G c env = Some e -> words e = inline_words c + charges G c.
Proof.
  induction c; cbn [expand inline_words charges]; intros env e E.
  all: repeat match type of E with
    | context[expand ?g ?a ?s] => destruct (expand g a s) eqn:?; try discriminate
    | context[?g !! ?i] => destruct (g !! i) eqn:?; try discriminate
    end.
  all: injection E as <-; cbn [words]; try reflexivity.
  all: repeat match goal with
    | I : forall _ _, expand _ ?c _ = _ -> _, E : expand _ ?c _ = Some _ |- _ =>
      specialize (I _ _ E)
    end.
  all: try lia; try (destruct c3; simpl; lia).
  all: rewrite !rename_tokens; simpl; lia.
Qed.

Lemma charge_bound {g n} (G : Ctx nat g) (c : compact g n) :
  charges G c <= longest G * inline_words c.
Proof.
  induction c; cbn [charges inline_words]; try nia.
  - destruct c3; nia.
  - pose proof (lookup_bound G f); nia.
Qed.

Fixpoint file_words {g} (F : file g) :=
  match F with empty_file => 1
  | entry prev c T => S (file_words prev + inline_words c + tokens T) end.
Fixpoint file_charges {g} (F : file g) :=
  match F with empty_file => 0
  | entry prev c _ => file_charges prev + charges (signature prev) c end.

Theorem statement_length_bound {g} (F : file g) :
  file_words F + file_charges F <= (1 + longest (signature F)) * file_words F.
Proof.
  induction F as [|g F IH c T]; simpl; [lia|].
  pose proof (charge_bound (signature F) c).
  pose proof (Nat.le_max_l (longest (signature F)) (tokens T)); nia.
Qed.

(** Number of large shared targets and the work of their rows. *)
Definition large h ds := filter (fun d => h <? d) ds.
Definition mass := fold_right Nat.add 0.
Lemma large_domains h ds : length (large h ds) * h <= mass ds.
Proof.
  induction ds as [|d ds IH]; simpl; [lia |].
  unfold large in *; simpl in *; destruct (Nat.ltb_spec0 h d); simpl; lia.
Qed.

Definition batch_slots n sizes :=
  let h := S (Nat.sqrt n) in n*h + length (large h sizes)*n.

Theorem batch_slots_bound n sizes : mass sizes <= n ->
  batch_slots n sizes <= 2 * n * S (Nat.sqrt n).
Proof.
  intro H; unfold batch_slots.
  pose proof (large_domains (S (Nat.sqrt n)) sizes).
  pose proof (Nat.sqrt_spec n).
  assert (length (large (S (Nat.sqrt n)) sizes) <= S (Nat.sqrt n)) by nia.
  nia.
Qed.

Fixpoint domains {g} (F : file g) : list nat :=
  match F with empty_file => nil | entry prev _ T => match T with
  | Π A _ => tokens A :: domains prev | _ => domains prev end end.

Lemma domain_mass {g} (F : file g) : mass (domains F) <= file_words F.
Proof. induction F; simpl; [lia |]; destruct t; simpl; lia. Qed.

Corollary file_batch_slots {g} (F : file g) :
  batch_slots (file_words F) (domains F) <= 2 * file_words F * S (Nat.sqrt (file_words F)).
Proof. apply batch_slots_bound, domain_mass. Qed.
