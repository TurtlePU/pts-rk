From Stdlib Require Import List Arith.PeanoNat.
Import ListNotations.

(** Applicative encoding of first-order MM0 expressions. Constructor names
    and parameter ordinals have separate constructors. The source machine
    checks operator arities and sorts before applying this argument. *)
Inductive expr := parameter (i : nat) | symbol (i : nat) | app (f x : expr).
Fixpoint instantiate (s : nat -> expr) e :=
  match e with parameter i => s i | symbol i => symbol i
  | app f x => app (instantiate s f) (instantiate s x) end.
Lemma compose s r e :
  instantiate s (instantiate r e) = instantiate (fun i => instantiate s (r i)) e.
Proof. induction e; cbn; congruence. Qed.

Definition equal : forall e f : expr, {e=f}+{e<>f}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition bindings := list (nat * expr).
Fixpoint lookup i (b : bindings) :=
  match b with [] => None | (j,x)::tl => if Nat.eqb i j then Some x else lookup i tl end.
Fixpoint match_at (p v : expr) (b : bindings) : option bindings :=
  match p with
  | parameter i => match lookup i b with
    | None => Some ((i,v)::b) | Some w => if equal w v then Some b else None end
  | symbol i => match v with symbol j => if Nat.eqb i j then Some b else None | _ => None end
  | app f a => match v with app g x =>
    match match_at f g b with Some b' => match_at a x b' | None => None end
    | _ => None end
  end.
Definition agrees (b : bindings) (s : nat -> expr) := forall i x, In (i,x) b -> s i=x.
Lemma lookup_in i b x : lookup i b = Some x -> In (i,x) b.
Proof.
  induction b as [|[j y] tl IH]; cbn; [discriminate|].
  destruct (Nat.eqb_spec i j); subst; cbn; [intros H; inversion H; auto|auto].
Qed.
Lemma match_instance p s b : agrees b s ->
  exists b', match_at p (instantiate s p) b = Some b' /\ agrees b' s.
Proof.
  revert b; induction p as [i|i|f F x X]; intros b B; cbn.
  - destruct (lookup i b) as [v|] eqn:H.
    + rewrite <- (B i v (lookup_in _ _ _ H)); destruct (equal (s i) (s i)); eauto; congruence.
    + eexists; split; [reflexivity|]. intros j y [Eq|Member]; [inversion Eq; auto|eauto].
  - rewrite Nat.eqb_refl; eauto.
  - destruct (F _ B) as [b' [E A]]; rewrite E; apply X; exact A.
Qed.

Record clause := rule { premises : list expr; conclusion : expr }.
(** A cited lemma has its own proof. Its actual premises are indexed in
    source order. The proof of an earlier lemma may itself cite earlier lemmas. *)
Inductive derivation (laws : list clause) : list expr -> expr -> Type :=
| hypothesis G i e : nth_error G i = Some e -> derivation laws G e
| axiom_call G r s : In r laws ->
    (forall i h, nth_error (premises r) i = Some h -> derivation laws G (instantiate s h)) ->
    derivation laws G (instantiate s (conclusion r))
| lemma_call G H e s : derivation laws H e ->
    (forall i h, nth_error H i = Some h -> derivation laws G (instantiate s h)) ->
    derivation laws G (instantiate s e).

Definition from_axiom laws e := exists r s, In r laws /\ instantiate s (conclusion r) = e.
Theorem proof_origin laws G e (d : derivation laws G e) :
  (exists i, nth_error G i = Some e) \/ from_axiom laws e.
Proof.
  induction d as [G i e H|G r s A args IH|G H e s body B args IH].
  - left; eauto.
  - right; exists r,s; auto.
  - destruct B as [[i E]|[r [t [A E]]]].
    + exact (IH i e E).
    + right; exists r,(fun i => instantiate s (t i)); split; [exact A|].
      rewrite <- compose,E; reflexivity.
Qed.

Definition apart laws e := forallb (fun r =>
  match match_at (conclusion r) e [] with Some _ => false | None => true end) laws.
Theorem forced_hypothesis laws G e (d : derivation laws G e) :
  apart laws e = true -> exists i, nth_error G i = Some e.
Proof.
  intros A; destruct (proof_origin _ _ _ d) as [H|[r [s [L <-]]]]; [exact H|].
  unfold apart in A. apply (proj1 (forallb_forall _ _)) with (x:=r) in A; [|exact L].
  destruct (match_instance (conclusion r) s [] ltac:(intros i x F; inversion F)) as [b [E _]].
  rewrite E in A; discriminate.
Qed.

Print Assumptions forced_hypothesis.
