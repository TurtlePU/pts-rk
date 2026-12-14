From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Ranks Reduction Inversions.
From PTSrk.Combinatory Require Import ContextualHilbert HilbertApplicative
  HilbertRegularity HilbertAbstraction.
From PTSrk.MM0Compiler.Forward Require Representation Search.
Import ContextualHilbert HilbertApplicative Representation.

(** At this point both operands are applicative programs and both recursive
    abstractions are available. B and C may depend on the bound x, and C may
    also mention the argument of f. No family abstraction is an input. *)
Definition application_case := forall n (Γ : Ctx nat n) A a (f x : Code (S n)) B C,
  Derivation Γ A (𝓤 a) ->
  @typ nat RankSorts (S n) (Γ & A) (expand f) (Π B C) ->
  @typ nat RankSorts (S n) (Γ & A) (expand x) B ->
  represented Γ (lam A (expand f)) -> represented Γ (lam A (expand x)) ->
  represented Γ (lam A (expand f $ expand x)).

Lemma from_hilbert {n} {Γ : Ctx nat n} {M T} (d : Derivation Γ M T) : represented Γ M.
Proof.
  destruct (derives_extract _ _ _ (inhabits d)) as [c [h s]]. exists c,T.
  split; [now apply derives_sound|exact s].
Qed.

Lemma constant {n} {Γ : Ctx nat n} {A a m T} (dA : Derivation Γ A (𝓤 a))
  (dm : Derivation Γ m T) : represented Γ (lam A (shift m)).
Proof.
  destruct (HilbertRegularity.derivation_type_correct dm) as [b [dT]].
  exact (from_hilbert (HilbertAbstraction.constant_abstract dA dT dm)).
Qed.

Theorem bracket_from_application (combine : application_case) : bracket.
Proof.
  intros n Γ A a c. induction c as [i|r|l|f IHf x IHx]; intros T dA typed;
    pose (ctx := derivation_context dA).
  - dependent elimination i as [fzero|fsucc i].
    + exact (from_hilbert (HilbertAbstraction.identity_abstract dA)).
    + exact (constant dA (context_variable ctx i)).
  - exact (constant dA (context_universe ctx r)).
  - cbn [expand]. rewrite <- lift_closed_shift. exact (constant dA (context_scheme ctx l)).
  - destruct (app_inversion RankSorts _ _ _ typed) as [B [C [hf [hx _]]]].
    exact (combine _ _ _ _ f x B C dA hf hx (IHf _ dA hf) (IHx _ dA hx)).
Qed.

Definition producer (combine : application_case) : Search.producer :=
  producer_from_bracket (bracket_from_application combine).

Print Assumptions bracket_from_application.
Print Assumptions producer.
