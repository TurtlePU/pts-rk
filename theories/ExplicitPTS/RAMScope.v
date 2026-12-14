From Stdlib Require Import List Arith.PeanoNat Bool.
From PTSrk.PTS Require Import Syntax.
From PTSrk.ExplicitPTS Require Import Framing RAMInput Projection Paths Judgment Views.

Local Notation "'let*' x ':=' a 'in' b" :=
  (match a with Some x => b | None => None end)
  (at level 200, x name, a at level 100, b at level 200).

Fixpoint index_at n k : option (Fin n) :=
  match n with
  | 0 => None
  | S m => match k with 0 => Some fzero | S j => option_map fsucc (index_at m j) end
  end.

Lemma index_at_number {n} (i : Fin n) : index_at n (number i) = Some i.
Proof. induction i; simpl; rewrite ?IHi; reflexivity. Qed.

Lemma number_index_at n : forall k i, index_at n k = Some i -> number i = k.
Proof.
  induction n; intros [|k] i H; simpl in H; try discriminate.
  - now inversion H.
  - destruct (index_at n k) as [j|] eqn:E; inversion H; simpl; f_equal; eauto.
Qed.

Fixpoint raw_node {n} (t : Term nat n) :=
  match t with
  | 𝓤 r => leaf (rSort r) | var i => leaf (rVar (number i))
  | Π a b => binary rPi (raw_node a) (raw_node b)
  | lam a b => binary rLam (raw_node a) (raw_node b)
  | app a b => binary rApp (raw_node a) (raw_node b)
  end.

Fixpoint raw_at n (x : node) : option (Term nat n) :=
  match x with
  | leaf (rSort r) => Some (𝓤 r)
  | leaf (rVar k) => option_map (@var nat n) (index_at n k)
  | binary rPi a b => let* u := raw_at n a in let* v := raw_at (S n) b in Some (Π u v)
  | binary rLam a b => let* u := raw_at n a in let* v := raw_at (S n) b in Some (lam u v)
  | binary rApp a b => let* u := raw_at n a in let* v := raw_at n b in Some (app u v)
  | _ => None
  end.

Fixpoint steps_node {n} (xs : list (nat * Term nat n)) :=
  match xs with nil => leaf done
  | (k,t)::rest => binary (step k) (raw_node t) (steps_node rest) end.
Definition path_node {n} (p : Paths.path n) :=
  binary Framing.path (raw_node (start p)) (steps_node (arrows p)).

Fixpoint steps_at n (x : node) : option (list (nat * Term nat n)) :=
  match x with
  | leaf done => Some nil
  | binary (step k) a b => let* t := raw_at n a in let* ts := steps_at n b in Some ((k,t)::ts)
  | _ => None end.

Definition path_at n (x : node) : option (Paths.path n) :=
  match x with
  | binary Framing.path a b =>
      let* t := raw_at n a in let* ts := steps_at n b in Some (Path t ts)
  | _ => None end.

Fixpoint explicit_node {n} (e : explicit n) :=
  match e with
  | variable i => leaf (eVar (number i)) | universe r => leaf (eSort r)
  | product d b => binary ePi (explicit_node d) (explicit_node b)
  | abstraction d t b => ternary eLam (explicit_node d) (raw_node t) (explicit_node b)
  | application a b f v => quaternary eApp (raw_node a) (raw_node b) (explicit_node f) (explicit_node v)
  | cast t d p => quaternary eCast (explicit_node t) (explicit_node d)
      (path_node (fst p)) (path_node (snd p))
  end.

Fixpoint explicit_at n (x : node) : option (explicit n) :=
  match x with
  | leaf (eVar k) => option_map variable (index_at n k)
  | leaf (eSort r) => Some (universe r)
  | binary ePi a b => let* u := explicit_at n a in let* v := explicit_at (S n) b in
      Some (product u v)
  | ternary eLam a b c => let* u := explicit_at n a in let* t := raw_at (S n) b in
      let* v := explicit_at (S n) c in Some (abstraction u t v)
  | quaternary eApp a b c d => let* u := raw_at n a in let* t := raw_at (S n) b in
      let* f := explicit_at n c in let* v := explicit_at n d in Some (application u t f v)
  | quaternary eCast a b c d => let* u := explicit_at n a in let* t := explicit_at n b in
      let* p := path_at n c in let* q := path_at n d in Some (cast u t (p,q))
  | _ => None end.

Fixpoint context_node {n} (D : context n) :=
  match D with empty => leaf cEmpty
  | extend G d => binary cExtend (context_node G) (explicit_node d) end.

Inductive telescope := telescope_of : forall {n}, context n -> telescope.
Fixpoint context_at (x : node) : option telescope :=
  match x with
  | leaf cEmpty => Some (telescope_of empty)
  | binary cExtend a b => let* G := context_at a in
      match G with @telescope_of n D => let* d := explicit_at n b in Some (telescope_of (extend D d)) end
  | _ => None end.

Inductive package := sequent : forall {n}, context n -> explicit n -> Term nat n -> package.
Definition claim_node (q : package) := match q with
  | sequent D e T => ternary Framing.judgment (context_node D) (explicit_node e) (raw_node T)
  end.
Definition claim_at (x : node) :=
  match x with
  | ternary Framing.judgment a b c => let* G := context_at a in
      match G with @telescope_of n D =>
        let* e := explicit_at n b in let* T := raw_at n c in Some (sequent D e T)
      end
  | _ => None end.

Lemma raw_complete {n} (t : Term nat n) : raw_at n (raw_node t) = Some t.
Proof. induction t; simpl; rewrite ?IHt1, ?IHt2, ?index_at_number; reflexivity. Qed.
Lemma steps_complete {n} (xs : list (nat * Term nat n)) : steps_at n (steps_node xs) = Some xs.
Proof. induction xs as [|[k t] xs IH]; simpl; rewrite ?IH, ?raw_complete; reflexivity. Qed.
Lemma path_complete {n} (p : Paths.path n) : path_at n (path_node p) = Some p.
Proof. destruct p; simpl; now rewrite raw_complete, steps_complete. Qed.
Lemma explicit_complete {n} (e : explicit n) : explicit_at n (explicit_node e) = Some e.
Proof.
  induction e; cbn [explicit_node explicit_at]; rewrite ?IHe1, ?IHe2, ?index_at_number, ?raw_complete, ?path_complete;
    try reflexivity; destruct c; reflexivity.
Qed.
Lemma context_complete {n} (D : context n) : context_at (context_node D) = Some (telescope_of D).
Proof. induction D; simpl; rewrite ?IHD, ?explicit_complete; reflexivity. Qed.
Lemma claim_complete (q : package) : claim_at (claim_node q) = Some q.
Proof. destruct q; simpl; now rewrite context_complete, explicit_complete, raw_complete. Qed.

(** Inverting a decoder reconstructs precisely its supplied tree. In
    particular unused binder annotations and both entire paths survive. *)
Local Ltac invert_fields H :=
  repeat match type of H with
  | context[match ?o with Some _ => _ | None => _ end] =>
      let E := fresh "field" in destruct o eqn:E; cbn [option_map] in H; try discriminate
  | context[option_map _ ?o] =>
      let E := fresh "field" in destruct o eqn:E; cbn [option_map] in H; try discriminate
  end; inversion H; subst; clear H.

Lemma raw_sound x : forall n t, raw_at n x = Some t -> raw_node t = x.
Proof.
  induction x; intros n u H; destruct t; cbn [raw_at] in H; try discriminate;
    invert_fields H; simpl; f_equal; eauto using number_index_at.
Qed.

Lemma steps_sound x : forall n s, steps_at n x = Some s -> steps_node s = x.
Proof.
  induction x; intros n s H; destruct t; cbn [steps_at] in H; try discriminate;
    invert_fields H; simpl; f_equal; eauto using raw_sound.
Qed.

Lemma path_sound n x p : path_at n x = Some p -> path_node p = x.
Proof.
  destruct x; destruct t; cbn [path_at]; intros H; try discriminate;
    invert_fields H; unfold path_node; simpl; f_equal; eauto using raw_sound, steps_sound.
Qed.

Lemma explicit_sound x : forall n e, explicit_at n x = Some e -> explicit_node e = x.
Proof.
  induction x; intros n e H; destruct t; cbn [explicit_at] in H; try discriminate;
    invert_fields H; cbn [explicit_node fst snd]; f_equal; eauto using raw_sound, path_sound.
  f_equal; eauto using number_index_at.
Qed.

Lemma context_sound x : forall n (D : context n),
  context_at x = Some (telescope_of D) -> context_node D = x.
Proof.
  induction x; intros n D H; destruct t; cbn [context_at] in H; try discriminate.
  - inversion H; reflexivity.
  - destruct (context_at x1) as [[m G]|] eqn:E; [|discriminate].
    destruct (explicit_at m x2) as [d|] eqn:F; [|discriminate].
    apply (f_equal (fun s => match s with Some (telescope_of B) => context_node B
                                   | None => leaf cEmpty end)) in H.
    simpl in H; rewrite <- H; f_equal; eauto using explicit_sound.
Qed.

Lemma claim_sound x q : claim_at x = Some q -> claim_node q = x.
Proof.
  destruct x; destruct t; cbn [claim_at]; intros H; try discriminate.
  destruct (context_at x1) as [[n D]|] eqn:E; [|discriminate].
  invert_fields H; simpl; f_equal; eauto using context_sound, explicit_sound, raw_sound.
Qed.

Lemma raw_arity {n} (t : Term nat n) : arities (raw_node t).
Proof. induction t; simpl; auto. Qed.
Lemma steps_arity {n} (ts : list (nat * Term nat n)) : arities (steps_node ts).
Proof. induction ts as [|[k t] ts IH]; simpl; auto using raw_arity. Qed.
Lemma path_arity {n} (p : Paths.path n) : arities (path_node p).
Proof. destruct p; simpl; auto using raw_arity, steps_arity. Qed.
Lemma explicit_arity {n} (e : explicit n) : arities (explicit_node e).
Proof. induction e; cbn [explicit_node arities]; repeat split; auto using raw_arity, path_arity, steps_arity. Qed.
Lemma context_arity {n} (D : context n) : arities (context_node D).
Proof. induction D; simpl; auto using explicit_arity. Qed.
Lemma claim_arity q : arities (claim_node q).
Proof. destruct q; simpl; auto using raw_arity, explicit_arity, context_arity. Qed.

(** For arbitrary raw input, including a bad tag, end offset, variable,
    path, or trailing record, acceptance is equivalent to a well-scoped
    encoding whose decoded sequent has an explicit derivation. *)
Definition decode xs :=
  if framed claim xs then let* x := recover xs in claim_at x else None.
Definition represents xs q :=
  (exists stop, parses claim 0 xs stop nil) /\ map code xs = spell (claim_node q) nil.
Theorem decode_exact xs q : decode xs = Some q <-> represents xs q.
Proof.
  unfold decode, represents; split.
  - destruct (framed claim xs) eqn:F; [|discriminate].
    destruct (recover xs) as [x|] eqn:R; [|discriminate].
    intros H; split; [now apply framing_exact |].
    rewrite (claim_sound _ _ H); now apply recover_sound.
  - intros [F E]; apply framing_exact in F; rewrite F.
    rewrite (recover_complete _ _ (claim_arity _) E); apply claim_complete.
Qed.

Definition accepts xs :=
  match decode xs with Some (sequent D e T) => check_tree D e T | None => false end.
Theorem raw_tree_checker xs : accepts xs = true <->
  exists n (D : context n) e T, represents xs (sequent D e T) /\ Judgment.judgment D e T.
Proof.
  unfold accepts; split.
  - destruct (decode xs) as [[n D e T]|] eqn:E; [|discriminate].
    intros H; exists n,D,e,T; split; [now apply decode_exact | now apply check_tree_spec].
  - intros [n [D [e [T [R J]]]]]; apply decode_exact in R; rewrite R.
    now apply check_tree_spec.
Qed.
