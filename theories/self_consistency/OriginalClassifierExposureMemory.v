(** Two limits of grading product elimination as an additional lambda
    application. Every judgment and exposure below uses the original PTS.
    The last theorem concerns the separate matched-grade memory device. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Preservation Ranks Reduction DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import MatchedGradeDevelopment.

Module OriginalClassifierExposureMemory.

(** The closed rank-one product I = (X : U1) -> X is itself an argument
    in U1. A variable of type I accepts I arbitrarily many times. *)
Definition identity_type {n} : Term nat n := Π (𝓤 1) (var fzero).
Definition identity_context : Ctx nat 1 := ε & identity_type.

Lemma identity_formation n (G : Ctx nat n) : typ G identity_type (𝓤 1).
Proof.
  apply typ_Π with (ℓₜ:=0) (ℓᵤ:=1); [constructor; reflexivity| |reflexivity].
  exact (typ_var (Γ:=G & 𝓤 1) fzero).
Qed.

Fixpoint identity_spine j : Term nat 1 :=
  match j with 0=>var fzero | S k=>app (identity_spine k) identity_type end.

Lemma identity_spine_typed j : typ identity_context (identity_spine j) identity_type.
Proof.
  induction j as [|j IH]; cbn [identity_spine].
  - exact (typ_var (Γ:=identity_context) fzero).
  - change (typ identity_context (app (identity_spine j) identity_type)
              (subst (var fzero) identity_type)).
    eapply typ_app; [exact IH|apply identity_formation].
Qed.

(** A genuine intervening beta step can also expose the same product
    repeatedly. A = (x : U0) -> U2, T = (h : A) -> h U0 and u = λx:U0.T.
    All three are normal. Each substitution in the codomain of T yields
    u U0, whose ordinary beta contraction returns T. *)
Definition domain {n} : Term nat n := Π (𝓤 0) (𝓤 2).
Definition body {n} : Term nat (S n) := app (var fzero) (𝓤 0).
Definition product {n} : Term nat n := Π domain body.
Definition argument {n} : Term nat n := lam (𝓤 0) product.
Definition unexposed {n} : Term nat n := subst body argument.
Definition context : Ctx nat 1 := ε & product.

Lemma domain_formation n (G : Ctx nat n) : typ G domain (𝓤 1).
Proof. apply typ_Π with (ℓₜ:=0) (ℓᵤ:=0); [constructor|constructor|]; reflexivity. Qed.

Lemma product_formation n (G : Ctx nat n) : typ G product (𝓤 2).
Proof.
  apply typ_Π with (ℓₜ:=1) (ℓᵤ:=2); [apply domain_formation| |reflexivity].
  change (typ (G & domain) (app (var fzero) (𝓤 0)) (subst (𝓤 2) (𝓤 0))).
  apply typ_app with (U:=𝓤 0); [exact (typ_var (Γ:=G & domain) fzero)|constructor; reflexivity].
Qed.

Lemma argument_typed n (G : Ctx nat n) : typ G argument domain.
Proof. eapply typ_λ; [constructor; reflexivity|apply product_formation]. Qed.

Lemma exposure n : step nat n unexposed product.
Proof. exact (step_beta nat n (𝓤 0) product (𝓤 0)). Qed.

Lemma unexposed_not_product n (A : Term nat n) B : unexposed <> Π A B.
Proof. discriminate. Qed.

Lemma normal_inputs n :
  normalb (@product n) = true /\ normalb (@argument n) = true /\ normalb (@domain n) = true.
Proof. repeat split; reflexivity. Qed.

Fixpoint spine j : Term nat 1 :=
  match j with 0=>var fzero | S k=>app (spine k) argument end.

Lemma spine_normal j : normalb (spine j) = true /\ isLambda (spine j) = false.
Proof.
  induction j as [|j [HN HL]]; cbn [spine normalb isLambda]; [auto|].
  rewrite HN, HL; auto.
Qed.

Theorem successive_exposures j :
  inhabited (wf context) /\ typ context (spine j) product /\
  typ context (spine (S j)) unexposed /\ step nat 1 unexposed product.
Proof.
  assert (WF : wf context) by (eapply wf_cons; [constructor|apply product_formation]).
  assert (E : def_equiv nat 1 unexposed product).
  { apply rtc_in, forward, exposure. }
  assert (H : typ context (spine j) product).
  { induction j as [|j IH]; cbn [spine].
    - exact (typ_var (Γ:=context) fzero).
    - eapply typ_conv; [|apply product_formation|exact E].
      change (typ context (app (spine j) argument) (subst body argument)).
      eapply typ_app; [exact IH|apply argument_typed]. }
  split; [constructor; exact WF|]. split; [exact H|]. split; [|apply exposure].
  change (typ context (app (spine j) argument) (subst body argument)).
  eapply typ_app; [exact H|apply argument_typed].
Qed.

(** In the translation Π X:U1.X ↦ λX.X a successful matched elimination
    returns its argument. A grade-valid identity has head grade strictly
    above its result, even when different occurrences have different pairs. *)
Import MatchedGradeDevelopment.MatchedGradeDevelopment.

Inductive identity_head {n} : term n -> Prop :=
| id_lambda a b A : identity_head (GLam a b A (GVar fzero))
| id_keep f m : identity_head f -> identity_head (GKeep f m).

Lemma identity_pair n (t : term n) : identity_head t -> forall G a b,
  valid G t -> matches a b t=true -> a=b.
Proof.
  intro IH; induction IH; intros G x y V HT; cbn [valid matches] in *.
  - destruct V as [_ [_ E]]. apply same_true in HT as [-> ->]; exact E.
  - eapply IHIH; [exact (proj1 V)|exact HT].
Qed.

Lemma identity_drop n G a b (f u : term n) :
  identity_head f -> valid G f -> valid G u -> grade G u=a -> matches a b f=true ->
  grade G (apply_head a b f u) < grade G f.
Proof.
  intros H V W EU HM. pose proof (identity_pair _ _ H _ _ _ V HM) as E.
  pose proof (matches_grade _ G _ _ _ HM) as EF.
  pose proof (proj2 (apply_valid _ _ _ _ _ _ V W EF EU)) as ER.
  rewrite ER, EF; unfold product_grade; lia.
Qed.

Inductive identity_applications {n} (G : Fin n -> nat) : term n -> nat -> term n -> Prop :=
| end_applications t : identity_applications G t 0 t
| next_application f u a b k t :
    identity_head f -> valid G f -> valid G u -> grade G u=a -> matches a b f=true ->
    identity_applications G (apply_head a b f u) k t ->
    identity_applications G f (S k) t.

Theorem identity_translation_cost n G (f t : term n) k :
  identity_applications G f k t -> k + grade G t <= grade G f.
Proof.
  intro H; induction H; [lia|].
  pose proof (identity_drop _ G a b f u H H0 H1 H2 H3); lia.
Qed.

(** The original rank is fixed at one; no fixed initial matched grade can
    support every length of this original classifier spine. *)
Theorem no_fixed_translation_grade R :
  inhabited (wf identity_context) /\ typ identity_context (identity_spine (S R)) identity_type /\
  forall n G (f t : term n), grade G f<=R -> ~identity_applications G f (S R) t.
Proof.
  split; [constructor; eapply wf_cons; [constructor|apply identity_formation]|].
  split; [apply identity_spine_typed|].
  intros n G f t HR H; pose proof (identity_translation_cost _ _ _ _ _ H); lia.
Qed.

End OriginalClassifierExposureMemory.
Print Assumptions OriginalClassifierExposureMemory.successive_exposures.
Print Assumptions OriginalClassifierExposureMemory.no_fixed_translation_grade.
