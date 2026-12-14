(** Specialize a named program and its dependent type by ORIGINAL
    substitution, under arbitrary remaining named arguments and contexts.
    Closed payloads remain symbolic during template assembly; their typing
    derivations are supplied by the already checked library. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRStructural.
From PTSrk.SelfConsistency Require Import NamedTemplates NamedBeta.

Module NamedDependentInstantiation.
Import CommonCodes Core Structural.

Theorem instantiate_evaluated {n} (G : Ctx nat n)
  (e : NamedTemplates.NamedTemplates.environment n)
  template type_template x c C t A d D :
  NamedTemplates.NamedTemplates.evaluate template
    (NamedTemplates.NamedTemplates.extend x e) = Some t ->
  NamedTemplates.NamedTemplates.evaluate type_template
    (NamedTemplates.NamedTemplates.extend x e) = Some A ->
  NamedTemplates.NamedTemplates.evaluate template
    (NamedTemplates.NamedTemplates.update e x c) = Some d ->
  NamedTemplates.NamedTemplates.evaluate type_template
    (NamedTemplates.NamedTemplates.update e x c) = Some D ->
  Typed G c C -> Typed (G & C) t A -> Typed G d D.
Proof.
  intros Et EA Ed ED Hc Ht.
  rewrite NamedBeta.NamedBeta.evaluate_substitution, Et in Ed.
  rewrite NamedBeta.NamedBeta.evaluate_substitution, EA in ED.
  cbn [option_map] in Ed, ED.
  injection Ed as <-; injection ED as <-.
  exact (Typing.substitution_lemma RankSorts c C t A Ht Hc).
Qed.

(** A closed payload can fill one named parameter while all other named
    arguments remain in an arbitrary original context. Its dependent result
    type is specialized by the same syntactic operation as the program. *)
Theorem instantiate_closed_context (xs : list nat)
  (G : Ctx nat (length xs)) template type_template x (c C : closed_term)
  t A d D :
  assemble template (x :: xs) = Some t ->
  assemble type_template (x :: xs) = Some A ->
  assemble (NamedTemplates.NamedTemplates.substitute_named x c template) xs = Some d ->
  assemble (NamedTemplates.NamedTemplates.substitute_named x c type_template) xs = Some D ->
  Typed ε c C -> Typed (G & lift_closed C) t A -> Typed G d D.
Proof.
  intros Et EA Ed ED Hc Ht.
  rewrite NamedTemplates.NamedTemplates.assemble_evaluate in Et, EA, Ed, ED.
  rewrite (NamedTemplates.NamedTemplates.evaluate_ext template _
    (NamedTemplates.NamedTemplates.names (x :: xs))
    (NamedTemplates.NamedTemplates.extend x (NamedTemplates.NamedTemplates.names xs))
    (NamedTemplates.NamedTemplates.names_extend x xs)) in Et.
  rewrite (NamedTemplates.NamedTemplates.evaluate_ext type_template _
    (NamedTemplates.NamedTemplates.names (x :: xs))
    (NamedTemplates.NamedTemplates.extend x (NamedTemplates.NamedTemplates.names xs))
    (NamedTemplates.NamedTemplates.names_extend x xs)) in EA.
  rewrite NamedTemplates.NamedTemplates.evaluate_substitute_named in Ed, ED.
  exact (instantiate_evaluated G (NamedTemplates.NamedTemplates.names xs)
    template type_template x (lift_closed c) (lift_closed C) t A d D
    Et EA Ed ED (lift_closed_typed G c C Hc) Ht).
Qed.

Theorem instantiate_closed_dependent template type_template x c C t A d D :
  assemble template (x :: nil) = Some t ->
  assemble type_template (x :: nil) = Some A ->
  assemble (NamedTemplates.NamedTemplates.substitute_named x c template) nil = Some d ->
  assemble (NamedTemplates.NamedTemplates.substitute_named x c type_template) nil = Some D ->
  Typed ε c C -> Typed (ε & C) t A -> Typed ε d D.
Proof.
  intros Et EA Ed ED Hc Ht.
  apply (instantiate_closed_context nil ε template type_template x c C t A d D
    Et EA Ed ED Hc).
  now rewrite lift_closed_zero.
Qed.

End NamedDependentInstantiation.
Print Assumptions NamedDependentInstantiation.instantiate_evaluated.
Print Assumptions NamedDependentInstantiation.instantiate_closed_context.
Print Assumptions NamedDependentInstantiation.instantiate_closed_dependent.
