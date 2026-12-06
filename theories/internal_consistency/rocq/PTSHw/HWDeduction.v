(** Compile the independent natural deduction calculus into Hw's original EA. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic.
From Hw Require Import Syntax Hilbert Theories CertifiedProofSearch LogicalCertificates TheoryHilbertContext.
From PTSHw Require Import HWArithmetic HWContext HWEquality.
Import ListNotations.
Module A := ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation ctx := (theory_context_derives TEA).

Lemma context_rename f G : map encode (map (Source.rename_formula f) G) =
  map (ren f) (map encode G).
Proof. rewrite !map_map; apply map_ext; intro p; apply formula_rename. Qed.

Lemma context_inclusion G D : incl G D -> incl (map encode G) (map encode D).
Proof. intros h a ha; apply in_map_iff in ha as [p [<- hp]]; apply in_map, h, hp. Qed.

Theorem compile_deduction G p (d : A.derives G p) : ctx (map encode G) (encode p).
Proof.
  induction d; cbn [encode map] in *.
  - apply TC_assumption; [now apply in_map|apply language].
  - apply TC_theorem, arithmetic_axiom; assumption.
  - eapply monotone; [exact IHd|now apply context_inclusion].
  - rewrite context_rename, formula_rename; now apply HWContext.rename.
  - apply theory_context_deduction; [apply language|exact IHd].
  - eapply TC_mp; eassumption.
  - now apply conjunction.
  - eapply conjunct_left; exact IHd.
  - eapply conjunct_right; exact IHd.
  - apply disjunction_left; [exact IHd|apply language].
  - apply theory_context_weaken; [apply language|exact IHd].
  - eapply disjunction_cases; eassumption.
  - eapply absurd; [exact IHd|apply language].
  - apply theory_context_deduction; [apply language|].
    apply theory_context_deduction; [apply language|].
    eapply clash; [apply first; apply language|apply under, first; apply language|reflexivity].
  - apply TC_generalize; unfold Source.shift_formula in IHd; rewrite context_rename in IHd; exact IHd.
  - rewrite instance_formula; apply theory_context_all_elim; [exact IHd|apply term_language].
  - eapply existential_intro; [apply language|apply term_language|rewrite <- instance_formula; exact IHd].
  - eapply existential_elim; [apply language|apply language|exact IHd1|].
    unfold Source.shift_formula in IHd2; rewrite context_rename, formula_rename in IHd2; exact IHd2.
  - apply TC_theorem; eapply object_checker_sound, check_logical_refl, term_language.
  - eapply replacement; eassumption.
Qed.

Corollary closed_proof p (d : A.derives [] p) : Provable TEA (encode p).
Proof. apply theory_context_empty_provable; exact (compile_deduction [] p d). Qed.

Definition checked_proof p (d : A.derives [] p) : Checked (axiom_formula TEA) (encode p) :=
  certified_single_proof (closed_proof p d).

Print Assumptions compile_deduction.
Print Assumptions checked_proof.
