(** The existing H natural-domain zero and successor laws transported
    through the choice-free functional cover of an arbitrary relational H
    model.  The conclusion uses the literal fixed Nat template. *)
From Hw Require Import Syntax Theories HInterpretation EARelationalSemantics
  HRelationalSemantics HRelationalCover HSetoidSemantics HSetoidFacts HStandardNumerals.
Unset Implicit Arguments.

Definition hrn_natural M a := er_formula_denote M (fun _ => a) h_nat_template.
Definition hrn_pair M (a b : er_carrier M) i := match i with 0 => a | _ => b end.

Section NaturalClosure.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : hr_model M).
Let A := hr_algebra M HM.
Let Cover := hrc_structure M.
Let HC := hrc_model M classic HM.

Theorem hrn_empty_natural a : er_formula_denote M (fun _ => a) (empty (Var 0)) -> hrn_natural M a.
Proof.
  intro Ha. apply (proj1 (hrc_embed_denote M A h_nat_template (fun _ => a) h_nat_template_language)).
  apply (proj2 (hss_nat_template_denote Cover classic (fun _ => hrc_const M a))).
  apply (hsn_empty_natural Cover classic HC (hrc_const M a)).
  apply (proj1 (hss_empty_denote Cover (fun _ => hrc_const M a) (Var 0))).
  exact (proj2 (hrc_embed_denote M A (empty (Var 0)) (fun _ => a) eq_refl) Ha).
Qed.

Theorem hrn_successor_natural a b : hrn_natural M a ->
  er_formula_denote M (hrn_pair M a b) (successor (Var 0) (Var 1)) -> hrn_natural M b.
Proof.
  intros Ha Hab. apply (proj1 (hrc_embed_denote M A h_nat_template (fun _ => b) h_nat_template_language)).
  apply (proj2 (hss_nat_template_denote Cover classic (fun _ => hrc_const M b))).
  apply (hss_nat_successor Cover classic HC (hrc_const M a) (hrc_const M b)).
  - apply (proj1 (hss_nat_template_denote Cover classic (fun _ => hrc_const M a))).
    exact (proj2 (hrc_embed_denote M A h_nat_template (fun _ => a) h_nat_template_language) Ha).
  - apply (proj1 (hss_successor_denote Cover classic
      (fun i => hrc_const M (hrn_pair M a b i)) (Var 0) (Var 1))).
    exact (proj2 (hrc_embed_denote M A (successor (Var 0) (Var 1)) (hrn_pair M a b) eq_refl) Hab).
Qed.

End NaturalClosure.

Print Assumptions hrn_empty_natural.
Print Assumptions hrn_successor_natural.
