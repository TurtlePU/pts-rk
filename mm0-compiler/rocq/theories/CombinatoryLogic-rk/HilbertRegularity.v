From PTSrk Require Import Syntax Context Reduction AbstractRewriting.
From PTSrk.Combinatory Require Import CatalogueHilbert ContextualHilbert
  HilbertProductGeneration.

(** Correctness of types INTERNAL to the literal contextual Hilbert system.
    The induction follows the actual H+ derivation. Its application case
    uses the proved Hilbert product-exposure theorem and the original beta
    rule; native correctness of types is not used to construct a premise.
    This theorem does not assert a deduction theorem or original-to-Hilbert
    completeness. *)
Module HilbertRegularity.
Import ContextualHilbert.

Theorem derivation_type_correct {n} {Gamma : Ctx nat n} {M A}
  (d : Derivation Gamma M A) :
  exists a, Derives Gamma A (𝓤 a).
Proof.
  induction d.
  - exists 0. constructor. apply h_universe.
  - exists (CatalogueHilbert.type_rank l).
    apply closed_embed, CatalogueHilbert.derive_declared_type.
  - exists a. constructor. exact (h_weak d d).
  - destruct IHd1 as [a [dA]]. exists a. constructor.
    exact (h_weak dA d2).
  - destruct IHd1 as [r dPi].
    destruct (HilbertProductGeneration.product_exposure A B r dPi) as [b [dB]].
    exists b. constructor.
    eapply h_subject_step; [exact (h_apply dB d2) | apply step_beta].
  - exists r. constructor. exact d2.
  - exact IHd.
  - destruct IHd as [a [dA]]. exists a. constructor.
    exact (h_subject_reduction dA r).
Qed.

Theorem type_correct {n} (Gamma : Ctx nat n) M A :
  Derives Gamma M A -> exists a, Derives Gamma A (𝓤 a).
Proof. intros [d]. exact (derivation_type_correct d). Qed.

Print Assumptions derivation_type_correct.
Print Assumptions type_correct.

End HilbertRegularity.
