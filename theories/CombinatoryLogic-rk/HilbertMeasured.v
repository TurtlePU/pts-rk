From Stdlib Require Import Arith.PeanoNat Lia Wellfounded.Inverse_Image Arith.Wf_nat.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction DefEq Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import ContextualHilbert CatalogueHilbert
  ProductExposure HilbertGeneration.

(** A finite sharing certificate for the EXISTING H+ rules.  [shared_let]
    records one proved premise and permits repeated references to that same
    vertex.  References are scoped: the newly bound premise is available
    only in the body, never in its own proof.  Erasure constructs H+ proofs;
    neither native typing nor a requested classifier/exposure theorem is a
    constructor premise.

    The natural index counts application, conversion, start and weakening
    vertices; reductions and catalogue leaves have weight zero.  This is
    a supplied sharing representation, not maximal global deduplication.
    In particular it does not silently identify an mpc prefix with an
    independently occurring minor proof.

    The measured results below cover axiom classifiers, shared start
    regularity, and exact product-prefix exposure over identical minors.
    They do NOT assert measured regularity/exposure for every H+ proof. *)
Module HilbertMeasured.
Import ContextualHilbert ProductExposure HilbertGeneration.

Record Judgment : Type := judgment {
  scope : nat;
  context : Ctx nat scope;
  subject : Term nat scope;
  classifier : Term nat scope
}.
Arguments judgment {scope} context subject classifier.

Definition Holds (j : Judgment) : Prop :=
  Derives (context j) (subject j) (classifier j).
Definition Pool := Judgment -> Prop.
Definition Empty : Pool := fun _ => False.

Inductive Extend (P : Pool) (j : Judgment) : Pool :=
| reference_here : Extend P j j
| reference_old k : P k -> Extend P j k.

Inductive Shared : Pool -> Judgment -> nat -> Prop :=
| shared_reference P j : P j -> Shared P j 0
| shared_universe P i : Shared P (judgment ε (𝓤 i) (𝓤 0)) 0
| shared_scheme P l : Shared P
    (judgment ε (CatalogueHilbert.subject l) (CatalogueHilbert.declared_type l)) 0
| shared_start P {n} {Γ : Ctx nat n} A a k :
    Shared P (judgment Γ A (𝓤 a)) k ->
    Shared P (judgment (Γ & A) (var fzero) (shift A)) (S k)
| shared_weak P {n} {Γ : Ctx nat n} M A B b k l :
    Shared P (judgment Γ M A) k -> Shared P (judgment Γ B (𝓤 b)) l ->
    Shared P (judgment (Γ & B) (shift M) (shift A)) (S (k + l))
| shared_apply P {n} {Γ : Ctx nat n} f x A B k l :
    Shared P (judgment Γ f (Π A B)) k -> Shared P (judgment Γ x A) l ->
    Shared P (judgment Γ (app f x) (subst B x)) (S (k + l))
| shared_convert P {n} {Γ : Ctx nat n} M A B r k l :
    Shared P (judgment Γ M A) k -> Shared P (judgment Γ B (𝓤 r)) l ->
    A =ᵝ B -> Shared P (judgment Γ M B) (S (k + l))
| shared_subject P {n} {Γ : Ctx nat n} M N A k :
    Shared P (judgment Γ M A) k -> M ↠ᵝ N ->
    Shared P (judgment Γ N A) k
| shared_type P {n} {Γ : Ctx nat n} M A B k :
    Shared P (judgment Γ M A) k -> A ↠ᵝ B ->
    Shared P (judgment Γ M B) k
| shared_let P j v k l :
    Shared P j k -> Shared (Extend P j) v l -> Shared P v (k + l).

Definition Realizes (P : Pool) : Prop := forall j, P j -> Holds j.

Theorem erase P j k : Shared P j k -> Realizes P -> Holds j.
Proof.
  intro d. induction d; intro HP.
  - apply HP. assumption.
  - constructor. constructor.
  - constructor. constructor.
  - destruct (IHd HP) as [dA]. constructor. exact (h_start dA).
  - destruct (IHd1 HP) as [dM]. destruct (IHd2 HP) as [dB].
    constructor. exact (h_weak dM dB).
  - destruct (IHd1 HP) as [df]. destruct (IHd2 HP) as [dx].
    constructor. exact (h_apply df dx).
  - destruct (IHd1 HP) as [dM]. destruct (IHd2 HP) as [dB].
    constructor. eapply h_convert; eassumption.
  - destruct (IHd HP) as [dM]. constructor.
    eapply h_subject_reduction; eassumption.
  - destruct (IHd HP) as [dM]. constructor.
    eapply h_type_reduction; eassumption.
  - apply IHd2. intros q Hq. destruct Hq.
    + apply IHd1. exact HP.
    + apply HP. assumption.
Qed.

Theorem closed_erase j k : Shared Empty j k -> Holds j.
Proof. intro H. eapply erase; [exact H | intros q Hq; contradiction]. Qed.

Theorem represent {n} {Γ : Ctx nat n} M A (d : Derivation Γ M A) :
  exists k, Shared Empty (judgment Γ M A) k.
Proof.
  induction d.
  - exists 0. apply shared_universe.
  - exists 0. apply shared_scheme.
  - destruct IHd as [k Hk]. exists (S k). eapply shared_start; exact Hk.
  - destruct IHd1 as [k Hk]. destruct IHd2 as [l Hl].
    exists (S (k + l)). eapply shared_weak; eassumption.
  - destruct IHd1 as [k Hk]. destruct IHd2 as [l Hl].
    exists (S (k + l)). eapply shared_apply; eassumption.
  - destruct IHd1 as [k Hk]. destruct IHd2 as [l Hl].
    exists (S (k + l)). eapply shared_convert; eassumption.
  - destruct IHd as [k Hk]. exists k. eapply shared_subject; eassumption.
  - destruct IHd as [k Hk]. exists k. eapply shared_type; eassumption.
Qed.

Theorem closed_iff j : Holds j <-> exists k, Shared Empty j k.
Proof.
  destruct j as [n Γ M A]. split.
  - intros [d]. exact (represent M A d).
  - intros [k Hk]. exact (closed_erase _ _ Hk).
Qed.

(** This order concerns actual finite certificates.  A declaration that
    generated families fit the same budget is deliberately absent. *)
Definition Certificate := sigT (fun j : Judgment =>
  sigT (fun k : nat => Shared Empty j k)).
Definition weight (d : Certificate) : nat := projT1 (projT2 d).
Definition Smaller (d e : Certificate) : Prop := weight d < weight e.

Theorem smaller_well_founded : well_founded Smaller.
Proof. exact (well_founded_ltof Certificate weight). Qed.

Theorem binary_premises_strict k l : k < S (k + l) /\ l < S (k + l).
Proof. lia. Qed.

(** The SAME declaration vertex is used twice by regularity of start.
    Both the source and classifier certificate have weight [S k]. *)
Theorem start_classifier P {n} {Γ : Ctx nat n} A a k :
  Shared P (judgment Γ A (𝓤 a)) k ->
  Shared P (judgment (Γ & A) (shift A) (𝓤 a)) (S k).
Proof.
  intro d. replace (S k) with (k + 1) by lia.
  eapply shared_let; [exact d |].
  change (Shared (Extend P (judgment Γ A (𝓤 a)))
    (judgment (Γ & A) (shift A) (shift (𝓤 a))) (S (0 + 0))).
  eapply shared_weak; apply shared_reference; constructor.
Qed.

Theorem atom_classifier P l : Shared P
  (judgment ε (CatalogueHilbert.declared_type l) (𝓤 (CatalogueHilbert.type_rank l))) 0.
Proof.
  rewrite <- CatalogueHilbert.type_code_exact,
    <- CatalogueHilbert.type_code_rank_exact.
  destruct (CatalogueHilbert.type_code l); cbn;
    [apply shared_universe | apply shared_scheme].
Qed.

(** Reduction and common-reduct alignment add no counted vertices. *)
Theorem apply_convertible P {n} {Γ : Ctx nat n} f x A A' B k l :
  Shared P (judgment Γ f (Π A B)) k ->
  Shared P (judgment Γ x A') l -> A =ᵝ A' ->
  Shared P (judgment Γ (app f x) (subst B x)) (S (k + l)).
Proof.
  intros df dx HA. apply def_equiv_prop in HA.
  destruct HA as [C [HC HC']]. eapply shared_apply with (A := C).
  - eapply shared_type; [exact df | apply Π_cong_l; exact HC].
  - eapply shared_type; [exact dx | exact HC'].
Qed.

(** A major prefix stores each ORIGINAL typed minor once.  Its two heads
    are the literal schema pair, not a desired exposure as an assumption. *)
Inductive Prefix (P : Pool) {n} (Γ : Ctx nat n) :
  Term nat n -> Term nat n -> Term nat n -> Term nat n ->
  list (Term nat n) -> Term nat n -> Term nat (S n) -> nat -> nat -> Prop :=
| prefix_done A B a b :
    Prefix P Γ (Π A B) (𝓤 a) (lam A B) (Π A (𝓤 b)) nil A B b 0
| prefix_argument A M T N U x X xs C D b k l :
    Shared P (judgment Γ x X) k -> A =ᵝ X ->
    Prefix P Γ (subst M x) (subst T x) (subst N x) (subst U x)
      xs C D b l ->
    Prefix P Γ (lam A M) (Π A T) (lam A N) (Π A U)
      (List.cons x xs) C D b (S (k + l)).

Theorem prefix_replay P {n} {Γ : Ctx nat n} M T N U xs A B b k :
  Prefix P Γ M T N U xs A B b k -> forall h,
  (Shared P (judgment Γ M T) h ->
    exists a, Shared P (judgment Γ (Π A B) (𝓤 a)) (h + k)) /\
  (Shared P (judgment Γ N U) h ->
    Shared P (judgment Γ (lam A B) (Π A (𝓤 b))) (h + k)).
Proof.
  intro d. induction d as [A B a b | A M T N U x X xs C D b k l dx HX ds IH]; intro h.
  - rewrite Nat.add_0_r. split; [intro H; exists a; exact H | auto].
  - destruct (IH (S (h + k))) as [IHl IHr].
    replace (h + S (k + l)) with (S (h + k) + l) by lia.
    split.
    + intro HM. apply IHl. eapply shared_subject.
      * eapply apply_convertible; eassumption.
      * apply rtc_in, step_beta.
    + intro HN. apply IHr. eapply shared_subject.
      * eapply apply_convertible; eassumption.
      * apply rtc_in, step_beta.
Qed.

Theorem prefix_erasure P {n} {Γ : Ctx nat n} M T N U xs A B b k :
  Prefix P Γ M T N U xs A B b k -> Realizes P ->
  ProductSpine Γ M T N U xs A B b.
Proof.
  intro H. induction H; intro HP; [constructor |].
  eapply product_argument with (X := X).
  - exact (erase P (judgment Γ x X) k H HP).
  - exact H0.
  - exact (IHPrefix HP).
Qed.

Theorem prefix_exact_target P {n} {Γ : Ctx nat n} M T N U xs A B b k h A' B' :
  Prefix P Γ M T N U xs A B b k -> Realizes P ->
  Shared P (judgment Γ N U) h -> apps M xs ↠ᵝ Π A' B' ->
  Shared P (judgment Γ (lam A' B') (Π A' (𝓤 b))) (h + k).
Proof.
  intros HS HP HN HR.
  pose proof (proj2 (prefix_replay _ _ _ _ _ _ _ _ _ _ HS h) HN) as HE.
  pose proof (prefix_erasure _ _ _ _ _ _ _ _ _ _ HS HP) as ES.
  pose proof (product_spine_target _ _ _ _ _ _ _ _ _ _ ES HR) as ET.
  destruct (rtc_Π_inversion _ _ _ _ ET) as [HA HB].
  eapply shared_type.
  - eapply shared_subject; [exact HE |].
    transitivity (lam A' B); [apply λ_cong_l; exact HA | apply λ_cong_r; exact HB].
  - apply Π_cong_l. exact HA.
Qed.

Print Assumptions erase.
Print Assumptions represent.
Print Assumptions closed_iff.
Print Assumptions smaller_well_founded.
Print Assumptions start_classifier.
Print Assumptions atom_classifier.
Print Assumptions apply_convertible.
Print Assumptions prefix_replay.
Print Assumptions prefix_erasure.
Print Assumptions prefix_exact_target.

End HilbertMeasured.
