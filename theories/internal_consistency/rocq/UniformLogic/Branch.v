(** Combine interpretations at their atomic formulas and domains. The
    selector is a closed sentence of functional Robinson arithmetic. *)
From Stdlib Require Import List.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.

Record scheme := Scheme {
 domain : forall n, term n -> formula n;
 atom : forall n, (nat -> term n) -> H.formula -> formula n
}.
Arguments domain _ {n} _.
Arguments atom _ {n} _ _.
Definition bind {n} (env : nat -> term n) i : term (S n) :=
 match i with O => variable fzero | S j => trename fsucc (env j) end.
Fixpoint translate (I : scheme) {n} (env : nat -> term n) (p : H.formula) : formula n :=
 match p with
 | H.Imp a b => implication (translate I env a) (translate I env b)
 | H.Not a => neg (translate I env a)
 | H.All b => universal (implication (domain I (variable fzero)) (translate I (bind env) b))
 | a => atom I env a
 end.
Fixpoint guard (s : formula 0) n : formula n :=
 match n with O => s | S k => frename fsucc (guard s k) end.
Definition choose {n} (s l r : formula n) :=
 conjunction (implication s l) (implication (neg s) r).
Definition mix (s : formula 0) (l r : scheme) : scheme :=
 Scheme (fun n x => choose (guard s n) (domain l x) (domain r x))
        (fun n env p => choose (guard s n) (atom l env p) (atom r env p)).

Definition entails {n} (s a b : formula n) := forall G,
 In s G -> derives G a -> derives G b.
Definition agrees {n} (s a b : formula n) := entails s a b /\ entails s b a.
Lemma under {n} G (a b : formula n) : derives G a -> derives (b::G) a.
Proof. intro d; apply (weakening _ a d); intros; now right. Qed.
Lemma here {n} G (a : formula n) : derives (a::G) a.
Proof. apply hypothesis; now left. Qed.
Lemma selected_left {n} (s a b : formula n) : agrees s (choose s a b) a.
Proof.
 split; intros G hs h.
 - eapply implication_elim; [eapply conjunction_left;exact h|exact (hypothesis _ _ _ hs)].
 - apply conjunction_intro; apply implication_intro; [now apply under|].
   apply source_ex_falso; eapply implication_elim; [apply here|apply hypothesis;now right].
Qed.
Lemma selected_right {n} (s a b : formula n) : agrees (neg s) (choose s a b) b.
Proof.
 split; intros G hs h.
 - eapply implication_elim; [eapply conjunction_right;exact h|exact (hypothesis _ _ _ hs)].
 - apply conjunction_intro; apply implication_intro; [|now apply under].
   apply source_ex_falso; eapply implication_elim; [exact (under G (neg s) s (hypothesis _ _ _ hs))|apply here].
Qed.
Lemma same {n} (s a : formula n) : agrees s a a.
Proof. split; intros G hs h; exact h. Qed.
Lemma arrow {n} (s a b c d : formula n) :
 agrees s a c -> agrees s b d -> agrees s (implication a b) (implication c d).
Proof.
 intros [ac ca] [bd db]; split; intros G hs h; apply implication_intro.
 - apply bd; [now right|]. eapply implication_elim; [exact (under _ _ _ h)|apply ca;[now right|apply here]].
 - apply db; [now right|]. eapply implication_elim; [exact (under _ _ _ h)|apply ac;[now right|apply here]].
Qed.

Lemma cancel_term {n m} (r : Fin n -> Fin m) (u : Fin m -> term n)
 (id : forall i, u (r i) = variable i) x : tsubst u (trename r x) = x.
Proof. induction x; cbn; congruence. Qed.
Lemma cancel_formula {n m} (r : Fin n -> Fin m) (u : Fin m -> term n)
 (id : forall i, u (r i) = variable i) a : fsubst u (frename r a) = a.
Proof.
 revert m r u id; induction a; intros m r u id; cbn; f_equal;
 try apply cancel_term; try apply IHa1; try apply IHa2; try exact id.
 all: apply IHa; intro i; dependent elimination i; cbn [weak lift_sub fin_match];
 [reflexivity|change (trename fsucc (u (r f)) = variable (fsucc f));now rewrite id].
Qed.
Lemma open_fresh {n} (a : formula (S n)) :
 instantiate (frename (weak (@fsucc n)) a) (variable fzero) = a.
Proof. unfold instantiate; apply cancel_formula; intro i; dependent elimination i; reflexivity. Qed.
Lemma universal_map {n} (s : formula n) (a b : formula (S n)) :
 entails (frename fsucc s) a b -> entails s (universal a) (universal b).
Proof.
 intros body G hs h; eapply implication_elim; [|exact h].
 apply implication_intro, universal_intro. apply body.
 - apply in_map; now right.
 - pose proof (universal_elim _ _ (frename (weak fsucc) a) (variable fzero) (here (map (frename fsucc) G) (frename fsucc (universal a)))) as h0; now rewrite open_fresh in h0.
Qed.
Lemma all {n} (s : formula n) (a b : formula (S n)) :
 agrees (frename fsucc s) a b -> agrees s (universal a) (universal b).
Proof. intros [ab ba]; split; now apply universal_map. Qed.

(** The same recursion proves both polarities. [pick] is used only by the
    proof of branch agreement; it never occurs in the uniform classifier. *)
Theorem alignment (s : formula 0) (l r : scheme) (pick : bool) p :
 forall n (env : nat -> term n),
 agrees (if pick then guard s n else neg (guard s n))
  (translate (mix s l r) env p) (translate (if pick then l else r) env p).
Proof.
 induction p; intros n' env; cbn [translate];
 try (destruct pick; [apply selected_left|apply selected_right]).
 - apply arrow; [apply IHp1|apply IHp2].
 - apply arrow; [apply IHp|apply same].
 - apply all, arrow.
   + destruct pick; [apply selected_left|apply selected_right].
   + destruct pick; apply IHp.
Qed.
Theorem on_left s l r p n (env : nat -> term n) :
 agrees (guard s n) (translate (mix s l r) env p) (translate l env p).
Proof. exact (alignment s l r true p n env). Qed.
Theorem on_right s l r p n (env : nat -> term n) :
 agrees (neg (guard s n)) (translate (mix s l r) env p) (translate r env p).
Proof. exact (alignment s l r false p n env). Qed.

Lemma cases {n} G (s a : formula n) :
 derives (s::G) a -> derives (neg s::G) a -> derives G a.
Proof.
 intros pos negcase; apply classical, implication_intro.
 eapply implication_elim; [apply here|].
 eapply implication_elim; [apply under, implication_intro;exact negcase|].
 apply implication_intro. eapply implication_elim; [apply under, here|].
 eapply weakening; [exact pos|]. intros x [<-|hx]; [now left|right;now right].
Qed.
Theorem merge s l r p n (env : nat -> term n) G :
 derives (guard s n::G) (translate l env p) ->
 derives (neg (guard s n)::G) (translate r env p) ->
 derives G (translate (mix s l r) env p).
Proof.
 intros L R; apply (cases G (guard s n)); [apply (proj2 (on_left s l r p n env))|
 apply (proj2 (on_right s l r p n env))]; auto using in_eq.
Qed.
Print Assumptions on_left.
Print Assumptions on_right.
Print Assumptions merge.
