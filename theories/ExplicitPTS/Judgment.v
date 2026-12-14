From PTSrk.PTS Require Import Syntax Context Typing.
From PTSrk Require Import Ranks.
From PTSrk.PTS Require Import DefEq Preservation.
From PTSrk.ExplicitPTS Require Import Paths.

Inductive explicit : nat -> Type :=
| variable {n} : Fin n -> explicit n
| universe {n} : nat -> explicit n
| product {n} : explicit n -> explicit (S n) -> explicit n
| abstraction {n} : explicit n -> Term nat (S n) -> explicit (S n) -> explicit n
| application {n} : Term nat n -> Term nat (S n) -> explicit n -> explicit n -> explicit n
| cast {n} : explicit n -> explicit n -> certificate n -> explicit n.

Fixpoint erase {n} (e : explicit n) : Term nat n :=
  match e with
  | variable i => var i
  | universe r => 𝓤 r
  | product d e => Π (erase d) (erase e)
  | abstraction d _ e => lam (erase d) (erase e)
  | application _ _ f a => app (erase f) (erase a)
  | cast e _ _ => erase e
  end.

(** The ordinary context is the pointwise erasure of the declarations.
    Context.index shifts across every intervening declaration, including
    the one that introduces the variable. *)
Fixpoint checks {n} (e : explicit n) : Ctx nat n -> Term nat n -> Prop :=
  match e with
  | variable i => fun G T => T = G !! i
  | universe _ => fun _ T => T = 𝓤 0
  | product d e => fun G T => exists i j, checks d G (𝓤 i) /\
      checks e (G & erase d) (𝓤 j) /\ T = 𝓤 (Nat.max (S i) j)
  | abstraction d B e => fun G T => (exists i, checks d G (𝓤 i)) /\
      checks e (G & erase d) B /\ T = Π (erase d) B
  | application A B f a => fun G T =>
      checks f G (Π A B) /\ checks a G A /\ T = B ◁ erase a
  | cast e d c => fun G T => checks e G (start (fst c)) /\
      (exists i, checks d G (𝓤 i)) /\ valid c (start (fst c)) (erase d) /\ T = erase d
  end.

Lemma unique_result {n} (e : explicit n) G A B :
  checks e G A -> checks e G B -> A = B.
Proof.
  revert G A B; induction e; simpl; intros G A B H K; try congruence;
    try solve [destruct H as [_ [_ ->]], K as [_ [_ ->]]; reflexivity].
  - destruct H as [i [j [D [E ->]]]], K as [i' [j' [D' [E' ->]]]].
    injection (IHe1 _ _ _ D D') as ->; injection (IHe2 _ _ _ E E') as ->; reflexivity.
  - destruct H as [_ [_ [_ ->]]], K as [_ [_ [_ ->]]]; reflexivity.
Qed.

Lemma erase_typing {n} (e : explicit n) G T :
  checks e G T -> @Typing.typ nat RankSorts n G (erase e) T.
Proof.
  revert G T; induction e; simpl; intros G T H.
  - subst; constructor.
  - subst; constructor; reflexivity.
  - destruct H as [i [j [D [E ->]]]]; eapply typ_Π; eauto; reflexivity.
  - destruct H as [[i D] [E ->]]; eapply typ_λ; eauto.
  - destruct H as [F [A ->]]; eapply typ_app; eauto.
  - destruct H as [E [[i D] [C ->]]]; eapply typ_conv; eauto.
    apply certificate_conversion; eauto.
Qed.

Lemma lift_typing {n} G (t T : Term nat n) :
  @Typing.typ nat RankSorts n G t T -> exists e, erase e = t /\ checks e G T.
Proof.
  induction 1.
  - exists (universe ℓ); subst; split; reflexivity || now rewrite H.
  - destruct IHtyp1 as [d [<- D]], IHtyp2 as [e [<- E]].
    exists (product d e); split; [reflexivity|]; simpl; exists ℓₜ, ℓᵤ.
    change (ℓ = Nat.max (S ℓₜ) ℓᵤ) in H1; subst; auto.
  - exists (variable i); split; reflexivity.
  - destruct IHtyp1 as [d [<- D]], IHtyp2 as [e [<- E]].
    exists (abstraction d T e); simpl; eauto 6.
  - destruct IHtyp1 as [f [<- F]], IHtyp2 as [a [<- A]].
    exists (application U T f a); simpl; eauto.
  - destruct IHtyp1 as [e [<- E]], IHtyp2 as [d [<- D]].
    apply certificate_conversion in H1 as [[l r] C].
    destruct C as [L [R Z]].
    exists (cast e d (l,r)); simpl; rewrite L; eauto 10.
Qed.

Inductive context : nat -> Type :=
| empty : context 0
| extend {n} : context n -> explicit n -> context (S n).

Fixpoint erase_context {n} (D : context n) : Ctx nat n :=
  match D with empty => ε | extend G d => erase_context G & erase d end.

Fixpoint checked_context {n} (D : context n) : Prop :=
  match D with
  | empty => True
  | extend G d => checked_context G /\ exists i, checks d (erase_context G) (𝓤 i)
  end.

Definition judgment {n} (D : context n) (e : explicit n) T :=
  checked_context D /\ checks e (erase_context D) T.

Lemma erase_wf {n} (D : context n) :
  checked_context D -> inhabited (@Preservation.wf nat RankSorts n (erase_context D)).
Proof.
  induction D; simpl.
  - intros _; constructor; constructor.
  - intros [W [i H]]; destruct (IHD W); constructor.
    eapply wf_cons; [eassumption | exact (erase_typing _ _ _ H)].
Qed.

Lemma lift_wf {n} (G : Ctx nat n) : @Preservation.wf nat RankSorts n G ->
  exists D, erase_context D = G /\ checked_context D.
Proof.
  intros W; induction W as [|n G T i W IH H].
  - exists empty; simpl; auto.
  - destruct IH as [D [<- WD]], (lift_typing _ _ _ H) as [d [<- E]].
    exists (extend D d); simpl; eauto.
Qed.

Theorem erasure_lifting {n} (G : Ctx nat n) (t T : Term nat n) :
  inhabited (@Preservation.wf nat RankSorts n G) /\ @Typing.typ nat RankSorts n G t T
  <-> exists D e, erase_context D = G /\ erase e = t /\ judgment D e T.
Proof.
  split.
  - intros [[W] H]; destruct (lift_wf _ W) as [D [<- WD]].
    destruct (lift_typing _ _ _ H) as [e [<- E]]; exists D, e; repeat split; assumption.
  - intros [D [e [<- [<- [W E]]]]]; split; [apply erase_wf | apply erase_typing]; assumption.
Qed.
