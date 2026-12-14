(** Classifier evidence introduces no larger term fields. This covers
    arbitrary actual witnesses, including lookup through enclosing binders,
    using derivation-independent auxiliary fields and bounded renaming. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadback
  NormalizationReadbackScripts NormalizedTypeJudgments NormalizedTypeStructure
  NormalizedTypeRenaming NormalizedTypeClassifier NormalizedTypingMemory
  NormalizedTypingMemoryUnique NormalizedFieldStructure.
Module NormalizedClassifierFields.
Import PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeRenaming.NormalizedTypeRenaming NormalizedTypeClassifier.NormalizedTypeClassifier
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedTypingMemoryUnique.NormalizedTypingMemoryUnique
  NormalizedFieldStructure.NormalizedFieldStructure.

Lemma subject_fields n (G:Ctx nat n) t T (P:typ G t T) : nodes t<=typing_fields P.
Proof. destruct P;cbn [typing_fields];lia. Qed.
Lemma type_fields n (G:Ctx nat n) t T (P:typ G t T) : nodes T<=typing_fields P.
Proof. destruct P;cbn [typing_fields];lia. Qed.

Theorem lookup_exists n : forall (G:Ctx nat n) (W:wf G) i,
  exists a (Q:typ G (G!!i) (𝓤 a)),typing_fields Q<=context_fields W.
Proof.
  induction n as [|n IH];intros G W i;[dependent elimination i|].
  dependent elimination W as [wf_extend G A a PA HA].
  dependent elimination i as [fzero|fsucc i].
  - exists a,(weakened _ _ _ _ PA _ _ PA HA).
    exact (weakened_fields _ _ _ _ PA _ _ PA HA (typing_fields PA) (Nat.le_refl _) (Nat.le_refl _)).
  - destruct (IH _ (context_of_typ PA) i) as [b [PB HB]].
    exists b,(weakened _ _ _ _ PB _ _ PA HA).
    apply (weakened_fields _ _ _ _ PB _ _ PA HA (typing_fields PA));[|reflexivity].
    pose proof (context_bound _ _ _ _ PA (context_of_typ PA));lia.
Qed.
Theorem lookup_fields n (G:Ctx nat n) (W:wf G) i a (P:typ G (G!!i) (𝓤 a)) :
  typing_fields P<=context_fields W.
Proof.
  destruct (lookup_exists _ G W i) as [b [Q HQ]].
  assert (a=b) by (eapply grade_unique;eassumption);subst b.
  rewrite (typing_fields_unique _ _ _ _ P Q);exact HQ.
Qed.

Theorem classifier_exists n (G:Ctx nat n) t T (P:typ G t T) :
  exists r (Q:typ G T (𝓤 r)),typing_fields Q<=typing_fields P.
Proof.
  destruct P as [n G i W|n G i W|
    n G Ann B A da a b PAnn HR PB|
    n G Ann t A B da a b PAnn HR PA PB HNB Pt|
    n G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR EC].
  - exists 0,(typ_sort G 0 W);reflexivity.
  - destruct (lookup_exists _ G W i) as [a [Q HQ]].
    exists a,Q;cbn [typing_fields];lia.
  - exists 0,(typ_sort G (Nat.max (S a) b) (context_of_typ PAnn)).
    pose proof (context_bound _ _ _ _ PAnn (context_of_typ PAnn));cbn [typing_fields nodes];lia.
  - pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
    exists (Nat.max (S a) b),(typ_product G A B A (quote A) a b PA (proj2 (quote_normal _ _ HA)) PB).
    pose proof (subject_fields _ _ _ _ PA);cbn [typing_fields nodes];repeat apply Nat.max_lub;lia.
  - exists b,PC;cbn [typing_fields];lia.
Qed.

Theorem classifier_fields n (G:Ctx nat n) t T (P:typ G t T) r (Q:typ G T (𝓤 r)) :
  typing_fields Q<=typing_fields P.
Proof.
  destruct (classifier_exists _ _ _ _ P) as [s [Q' HQ]].
  assert (r=s) by (eapply grade_unique;eassumption);subst s.
  rewrite (typing_fields_unique _ _ _ _ Q Q');exact HQ.
Qed.
Corollary extracted_classifier n (G:Ctx nat n) t T (P:typ G t T) :
  typing_fields (projT2 (classifier _ _ _ _ P))<=typing_fields P.
Proof. apply (classifier_fields _ _ _ _ P). Qed.
End NormalizedClassifierFields.
Print Assumptions NormalizedClassifierFields.lookup_exists.
Print Assumptions NormalizedClassifierFields.lookup_fields.
Print Assumptions NormalizedClassifierFields.classifier_exists.
Print Assumptions NormalizedClassifierFields.classifier_fields.
Print Assumptions NormalizedClassifierFields.extracted_classifier.
