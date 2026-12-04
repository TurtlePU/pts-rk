(** Actual classifier extraction and enclosing-binder transport for the
    auxiliary normalized-type data. No general conversion witness is built. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedTypeJudgments
  NormalizedTypeStructure NormalizedTypeRenaming NormalizedTypeViews.

Module NormalizedTypeClassifier.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeRenaming.NormalizedTypeRenaming
  NormalizedTypeViews.NormalizedTypeViews.

Definition lookup_classifier n : forall (G : Ctx nat n) (W : wf G) i,
  sigT (fun a : nat=>typ G (G !! i) (𝓤 a)).
Proof.
  induction n as [|n IH]; intros G W i; [dependent elimination i|].
  dependent elimination W; dependent elimination i as [fzero|fsucc i].
  - exists a; exact (weakened _ _ _ _ t _ _ t e).
  - destruct (IH _ (context_of_typ t) i) as [b PB].
    exists b; exact (weakened _ _ _ _ PB _ _ t e).
Defined.

Definition classifier n (G : Ctx nat n) t T (P : typ G t T) :
  sigT (fun r : nat=>typ G T (𝓤 r)).
Proof.
  destruct P as [n G i W|n G i W|
    n G Ann B A da a b PAnn HR PB|
    n G Ann t A B da a b PAnn HR PA PB HNB Pt|
    n G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR HE].
  - exists 0; exact (typ_sort G 0 W).
  - exact (lookup_classifier n G W i).
  - exists 0; exact (typ_sort G (Nat.max (S a) b) (context_of_typ PAnn)).
  - exists (Nat.max (S a) b).
    pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
    destruct (quote_normal _ _ HA) as [HCQ HRQ].
    exact (typ_product G A B A (quote A) a b PA HRQ PB).
  - exists b; exact PC.
Defined.

Definition prefix_wf m n : forall (G : Ctx nat (m+n)), wf G -> wf (@shrink nat m n G).
Proof.
  induction m as [|m IH]; intros G W; [exact W|].
  dependent elimination W; apply IH; exact (context_of_typ t).
Defined.

Definition unshrink m n : forall (G : Ctx nat (m+n)), wf G -> forall t T,
  typ (shrink G) t T -> typ G (rename up t) (rename up T).
Proof.
  induction m as [|m IH]; intros G W t T P.
  - change (typ G (rename (fun i=>i) t) (rename (fun i=>i) T)).
    rewrite !rename_id; exact P.
  - dependent elimination W.
    rewrite <- !shift_up.
    exact (weakened _ _ _ _ (IH _ (context_of_typ t0) _ _ P) _ _ t0 e).
Defined.

Definition selected_classifier m n (G : Ctx nat (S m+n)) T a
  (PD : typ (shrink G) (squeeze G) (𝓤 a)) (PV : typ G (var division) T) :
  typ G T (𝓤 a).
Proof.
  apply (variable_classifier _ _ _ _ _ PV).
  rewrite <- squeeze_prop.
  exact (unshrink (S m) n G (context_of_typ PV) _ _ PD).
Defined.

End NormalizedTypeClassifier.
Print Assumptions NormalizedTypeClassifier.lookup_classifier.
Print Assumptions NormalizedTypeClassifier.classifier.
Print Assumptions NormalizedTypeClassifier.prefix_wf.
Print Assumptions NormalizedTypeClassifier.unshrink.
Print Assumptions NormalizedTypeClassifier.selected_classifier.
