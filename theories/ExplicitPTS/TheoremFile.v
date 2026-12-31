From Stdlib Require Import List Lia.
From PTSrk.PTS Require Import Syntax Context Typing.
From PTSrk Require Import Ranks.
From PTSrk.ExplicitPTS Require Import Paths Judgment Demands.

(** A signature occupies the outermost part of the index space. For
    example, under two local binders its first index is 2. Thus literals
    and variables have the original scoped syntax. The abbreviation carries
    a separate index into the earlier statements, even under a binder. *)
Inductive compact (g : nat) : nat -> Type :=
| atom {n} : Fin n -> compact g n
| sort {n} : nat -> compact g n
| pi {n} : compact g n -> compact g (S n) -> compact g n
| lambda {n} : compact g n -> Term nat (S n) -> compact g (S n) -> compact g n
| apply_term {n} : Term nat n -> Term nat (S n) -> compact g n -> compact g n -> compact g n
| convert {n} : compact g n -> compact g n -> certificate n -> compact g n
| use_theorem {n} : Fin g -> compact g n -> compact g n.

Fixpoint expand {g n} (G : Ctx nat g) (c : compact g n) :
    (Fin g -> Fin n) -> option (explicit n) :=
  match c with
  | atom _ i => fun _ => Some (variable i)
  | sort _ r => fun _ => Some (universe r)
  | pi _ a b => fun env => match expand G a env, expand G b (fun i => fsucc (env i)) with
      | Some x, Some y => Some (product x y) | _,_ => None end
  | lambda _ a B b => fun env => match expand G a env, expand G b (fun i => fsucc (env i)) with
      | Some x, Some y => Some (abstraction x B y) | _,_ => None end
  | apply_term _ A B f a => fun env => match expand G f env, expand G a env with
      | Some x, Some y => Some (application A B x y) | _,_ => None end
  | convert _ t a p => fun env => match expand G t env, expand G a env with
      | Some x, Some y => Some (cast x y p) | _,_ => None end
  | use_theorem _ i a => fun env => match G !! i, expand G a env with
      | Π A B, Some x =>
        Some (application (rename env A) (rename (weak env) B) (variable (env i)) x)
      | _,_ => None end
  end.

Inductive file : nat -> Type :=
| empty_file : file 0
| entry {g} : file g -> compact g g -> Term nat g -> file (S g).

Fixpoint signature {g} (F : file g) : Ctx nat g :=
  match F with empty_file => ε | entry prev _ T => signature prev & T end.

Fixpoint checked_file {g} (F : file g) : Prop :=
  match F with
  | empty_file => True
  | entry prev c T => checked_file prev /\
      exists e, expand (signature prev) c (fun i => i) = Some e /\ checks e (signature prev) T
  end.

(** Eliminate the most recent global first. Substitution acts on the
    annotation as well as on the body, even when the proof is a lambda. *)
Fixpoint instantiate {g} (F : file g) : Term nat g -> option (Term nat 0) :=
  match F in file k return Term nat k -> option (Term nat 0) with
  | empty_file => Some
  | entry prev c _ => fun t =>
      match expand (signature prev) c (fun i => i) with
      | Some e => instantiate prev (t ◁ erase e)
      | None => None end
  end.

Theorem eliminate_globals {g} (F : file g) : checked_file F ->
  forall t T, @typ nat RankSorts g (signature F) t T ->
  exists u U, instantiate F t = Some u /\ instantiate F T = Some U /\
              @typ nat RankSorts 0 ε u U.
Proof.
  induction F as [|g F IH c A]; simpl.
  - eauto.
  - intros [WF [e [E H]]] t T K; rewrite E.
    apply IH; [exact WF |].
    eapply substitution_lemma; [exact K | exact (erase_typing _ _ _ H)].
Qed.

Fixpoint inline {g n} (e : explicit n) : compact g n :=
  match e with
  | variable i => atom g i
  | universe r => sort g r
  | product d b => pi g (inline d) (inline b)
  | abstraction d B b => lambda g (inline d) B (inline b)
  | application A B f a => apply_term g A B (inline f) (inline a)
  | cast t d p => convert g (inline t) (inline d) p
  end.

Lemma expand_inline {g n} G (e : explicit n) : forall env : Fin g -> Fin n,
  expand G (inline e) env = Some e.
Proof. induction e; simpl; intros; rewrite ?IHe1, ?IHe2; reflexivity. Qed.

Theorem one_entry (t T : Term nat 0) : @typ nat RankSorts 0 ε t T ->
  exists c e, checked_file (entry empty_file c T) /\
    expand ε c (fun i => i) = Some e /\ erase e = t.
Proof.
  intros H; destruct (lift_typing _ _ _ H) as [e [E K]].
  exists (inline e), e; simpl; rewrite expand_inline; repeat split; eauto.
Qed.
