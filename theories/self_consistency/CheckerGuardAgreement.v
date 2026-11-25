(** Exact compatibility with the PREVIOUS finite rejection schema.
    Finite source generation and its old finite-case guard have identical
    raw types.  This module deliberately imports the old rejection proof;
    its certification uses external normalization/canonicity.  It is not
    an independent internal proof of uniform negative-branch construction. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.Combinatory Require Import ChurchFinite FiniteNormalForms
  HornProofEncoding IndexedHornEncoding IndexedHornSoundness FiniteGeneratedCodes.
From PTSrk.SelfConsistency Require Import FiniteCaseGuards FiniteFragmentTables
  FiniteFragmentRejection CheckerHornGeneration CheckerNegativeBridge CheckerTruthCoherence.
Import ListNotations.

Module CheckerGuardAgreement.
Import CommonCodes DirectRKernel.Core Structural.
Module CF := ChurchFinite.ChurchFinite.
Module F := FiniteGeneratedCodes.FiniteGeneratedCodes.
Module I := IndexedHornEncoding.IndexedHornEncoding.
Module IS := IndexedHornSoundness.IndexedHornSoundness.
Module E := HornProofEncoding.HornProofEncoding.
Module FG := FiniteCaseGuards.FiniteCaseGuards.
Module FT := FiniteFragmentTables.FiniteFragmentTables.
Module FR := FiniteFragmentRejection.FiniteFragmentRejection.
Module N := CheckerHornGeneration.CheckerHornGeneration.
Module NB := CheckerNegativeBridge.CheckerNegativeBridge.
Module TC := CheckerTruthCoherence.CheckerTruthCoherence.
Local Notation Typed := (@typ nat RankSorts _).

Lemma selector_lift k (i : Fin k) n :
  @lift_closed n (@CF.selector 0 0 k i) = @CF.selector n 0 k i.
Proof. unfold lift_closed; apply CF.selector_rename. Qed.

Theorem cases_body k (xs : list (Fin k)) : forall n (P q : Term nat n),
  FG.cases_type (map (@CF.selector 0 0 k) xs) P (app P q) =
  I.body (F.facts_on xs) P q.
Proof.
  induction xs as [|i xs IH]; intros n P q; cbn [map FG.cases_type F.facts_on].
  - reflexivity.
  - rewrite IS.body_cons; cbn [E.rule_type].
    unfold FG.point_type; rewrite selector_lift; unfold Arrow.
    f_equal. unfold shift at 1.
    rewrite FG.cases_type_rename; cbn [rename]. apply IH.
Qed.

Theorem guard_generated_equal {n} b (q : Term nat n) :
  FR.guard b q = NB.generated b q.
Proof.
  unfold FR.guard,FR.points,FG.guard_type,FG.motive_type,
    NB.generated,F.generated,F.predicate_type,F.facts,
    FT.point,FT.domain,FT.arity,N.count.
  unfold Arrow,lift_closed at 1; rewrite CF.choice_type_rename.
  f_equal. apply cases_body.
Qed.

Theorem source_type_agreement b : FT.domain b = @N.source_type 0 b.
Proof. reflexivity. Qed.
Theorem table_agreement b : FT.bottom_program b = @NB.table 0 b true.
Proof. reflexivity. Qed.
Theorem holds_agreement {n} (v : Term nat n) : FT.holds v = NB.holds v.
Proof. reflexivity. Qed.
Theorem motive_agreement b : FR.motive b = @NB.motive 0 b true.
Proof.
  unfold FR.motive,FT.rejection_motive,NB.motive,NB.negative,NB.accepted,Neg.
  rewrite table_agreement. unfold shift at 1; rewrite rename_as_replace,NB.table_replace.
  reflexivity.
Qed.

Theorem rejection_type_agreement b :
  FR.rejection_type b = @NB.consumer_type 0 b true.
Proof.
  unfold FR.rejection_type,FG.elimination_type.
  change (Π (FT.domain b)
    (Arrow (FR.guard b (var fzero)) (app (lift_closed (FR.motive b)) (var fzero))) =
    @NB.consumer_type 0 b true).
  rewrite guard_generated_equal,motive_agreement.
  unfold NB.consumer_type,F.uniform_type,F.elimination_at_type,Arrow.
  f_equal. f_equal. unfold lift_closed,shift.
  rewrite !rename_as_replace; cbn [replace]; rewrite !NB.motive_replace.
  reflexivity.
Qed.

Definition rejection {n} b : Term nat n := lift_closed (FR.rejection b).
Theorem rejection_typed {n} (G : Ctx nat n) b :
  Typed G (rejection b) (NB.exact_consumer_type b true).
Proof.
  pose proof (FR.rejection_typed b) as H.
  rewrite rejection_type_agreement in H.
  assert (Typed ε (FR.rejection b) (NB.exact_consumer_type b true)) as H'.
  { eapply typ_conv; [exact H|apply NB.exact_consumer_type_sorted|
      apply NB.D.reduction_equiv,NB.consumer_type_beta]. }
  pose proof (lift_closed_typed G _ _ H') as H''.
  unfold lift_closed at 2 in H''; rewrite rename_as_replace,NB.exact_consumer_type_replace in H''.
  exact H''.
Qed.
Theorem rejection_type_sorted {n} (G : Ctx nat n) b :
  Typed G (NB.exact_consumer_type b true) (𝓤 4).
Proof. apply NB.exact_consumer_type_sorted. Qed.

Theorem arbitrary_acceptance_refuted {n} (G : Ctx nat n) b q e a :
  Typed G q (N.source_type b) -> Typed G e (NB.generated b q) ->
  Typed G a (NB.accepted b true q) ->
  Typed G (app (app (app (rejection b) q) e) a) NB.bot.
Proof.
  intros HQ HE HA; apply arrow_application with (A:=NB.accepted b true q); [|exact HA].
  apply arrow_application with (A:=NB.generated b q); [|exact HE].
  eapply application_as; [apply rejection_typed|exact HQ|].
  unfold subst; rewrite replace_arrow; unfold NB.generated.
  rewrite F.generated_replace,NB.negative_replace; reflexivity.
Qed.

Definition refute_body {n} b (q e h : Term nat n) :=
  app (app (app (rejection b) q) e) (TC.recover_body b true q e h).
Theorem refute_body_typed {n} (G : Ctx nat n) b q e h :
  Typed G q (N.source_type b) -> Typed G e (NB.generated b q) ->
  Typed G h (NB.horn b true q) -> Typed G (refute_body b q e h) NB.bot.
Proof. intros HQ HE HH; apply arbitrary_acceptance_refuted;
  [exact HQ|exact HE|now apply TC.arbitrary_horn_acceptance]. Qed.

Lemma horn_rename b bottom m n (rho : Fin m -> Fin n) q :
  rename rho (NB.horn b bottom q) = NB.horn b bottom (rename rho q).
Proof. rewrite !rename_as_replace,NB.horn_replace; reflexivity. Qed.
Lemma refuter_at_rename b bottom m n (rho : Fin m -> Fin n) q :
  rename rho (NB.refuter_at b bottom q) = NB.refuter_at b bottom (rename rho q).
Proof. rewrite !rename_as_replace,NB.refuter_at_replace; reflexivity. Qed.

Definition refute_horn {n} b (q e : Term nat n) :=
  lam (NB.horn b true q) (refute_body b (shift q) (shift e) (var fzero)).
Theorem refute_horn_typed {n} (G : Ctx nat n) b q e :
  Typed G q (N.source_type b) -> Typed G e (NB.generated b q) ->
  Typed G (refute_horn b q e) (Arrow (NB.horn b true q) NB.bot).
Proof.
  intros HQ HE; unfold refute_horn,Arrow; eapply typ_λ; [apply NB.horn_sorted,HQ|].
  unfold NB.bot; rewrite <- lift_closed_shift.
  apply refute_body_typed.
  - unfold N.source_type; rewrite <- (@I.code_type_rename (N.count b) n (S n) fsucc).
    apply weakening,HQ.
  - unfold NB.generated,shift; rewrite <- F.generated_rename. apply weakening,HE.
  - unfold shift; rewrite <- horn_rename. exact (tV (G & NB.horn b true q) fzero).
Qed.

Definition refute_source {n} b (q : Term nat n) :=
  lam (NB.generated b q) (refute_horn b (shift q) (var fzero)).
Theorem refute_source_typed {n} (G : Ctx nat n) b q :
  Typed G q (N.source_type b) ->
  Typed G (refute_source b q) (NB.refuter_at b true q).
Proof.
  intro HQ; unfold refute_source,NB.refuter_at; eapply tLam; [apply NB.generated_sorted,HQ|].
  unfold shift; rewrite rename_arrow,horn_rename.
  unfold NB.bot; rewrite rename_lift_closed.
  apply refute_horn_typed.
  - unfold N.source_type; rewrite <- (@I.code_type_rename (N.count b) n (S n) fsucc).
    apply weakening,HQ.
  - unfold NB.generated; rewrite <- F.generated_rename.
    exact (tV (G & NB.generated b q) fzero).
Qed.

Definition refuter {n} b : Term nat n :=
  lam (N.source_type b) (refute_source b (var fzero)).
Theorem refuter_typed {n} (G : Ctx nat n) b :
  Typed G (refuter b) (NB.refuter_type b true).
Proof.
  unfold refuter,NB.refuter_type; eapply typ_λ; [apply N.source_type_sorted|].
  apply refute_source_typed; unfold N.source_type.
  rewrite <- (@I.code_type_rename (N.count b) n (S n) fsucc).
  exact (tV (G & N.source_type b) fzero).
Qed.
Theorem refuter_type_sorted {n} (G : Ctx nat n) b :
  Typed G (NB.refuter_type b true) (𝓤 4).
Proof. apply NB.refuter_type_sorted. Qed.
Theorem arbitrary_horn_refuted {n} (G : Ctx nat n) b q e h :
  Typed G q (N.source_type b) -> Typed G e (NB.generated b q) ->
  Typed G h (NB.horn b true q) ->
  Typed G (app (app (app (refuter b) q) e) h) NB.bot.
Proof. intros; apply (NB.refuter_application G b true); auto using refuter_typed. Qed.

End CheckerGuardAgreement.
