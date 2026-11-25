(** Low Boolean observations survive refuted input, without manufacturing
    a high-rank Analysis witness or changing a resource classifier.
    Holds is literally the existing b U1 Top Bottom observation.  The only
    canonicality assumption is the existing Can2 of the target Boolean.
    This is a local native interface, not original-PTS semantic soundness. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import GuardedTables.
Import ListNotations.

Module LowValidityObservations.
Import CommonCodes Core Structural.

Definition B := NClosed GuardedTables.GuardedTables.boolean.
Definition Holds b := napps b [NSort 1; NClosed Top; NClosed Bottom].
Definition Can b := GuardedTables.GuardedTables.Can 2 b.
Definition Observation x y := nArrow (Holds x) (Holds y).
Definition holds_at {n} (b : Term nat n) :=
  app (app (app b (𝓤 1)) (lift_closed Top)) (lift_closed Bottom).
Definition can_at {n} (b : Term nat n) :=
  app (lift_closed (GuardedTables.GuardedTables.can 2)) b.
Definition observation := close
  (nlams [(0,B);(1,B)] (Observation (NVar 0) (NVar 1))) eq_refl.

Theorem observation_sorted : Typed ε observation
  (Arrow GuardedTables.GuardedTables.boolean
    (Arrow GuardedTables.GuardedTables.boolean (𝓤 2))).
Proof. RkCheck.certify_with 128. Qed.

(** The motive Bottom -> Holds(b) has EXACT rank two.  In the false
    branch the supplied Bottom is returned; no higher elimination is used. *)
Definition abort_arguments := [(0,B);(1,Can (NVar 0))].
Definition abort_type := close
  (npis abort_arguments (nArrow (NClosed Bottom) (Holds (NVar 0)))) eq_refl.
Definition abort := close (nlams abort_arguments
  (napps (NVar 1)
    [NLam 20 B (nArrow (NClosed Bottom) (Holds (NVar 20)));
     NLam 21 (NClosed Bottom) (NClosed top_proof);
     NLam 21 (NClosed Bottom) (NVar 21)])) eq_refl.
Definition abort_at {n} (b g h : Term nat n) :=
  app (app (app (lift_closed abort) b) g) h.

Theorem abort_type_sorted : Typed ε abort_type (𝓤 4).
Proof. RkCheck.certify_with 256. Qed.
Theorem abort_typed : Typed ε abort abort_type.
Proof. RkCheck.certify_with 256. Qed.

(** The literal rejected observation is the same low Bottom by native
    conversion.  This exposes the failure case without a second program. *)
Definition false_source_type := close
  (npis abort_arguments
    (Observation GuardedTables.GuardedTables.F (NVar 0))) eq_refl.
Theorem false_source_type_sorted : Typed ε false_source_type (𝓤 4).
Proof. RkCheck.certify_with 256. Qed.
Theorem false_source_typed : Typed ε abort false_source_type.
Proof. RkCheck.certify_with 256. Qed.

(** Arbitrary open inputs, not just standard Boolean quotations. *)
Theorem abort_application {n} (G : Ctx nat n) b g h :
  Typed G b (lift_closed GuardedTables.GuardedTables.boolean) ->
  Typed G g (can_at b) -> Typed G h (lift_closed Bottom) ->
  Typed G (abort_at b g h) (holds_at b).
Proof.
  intros Hb Hg Hh.
  pose proof (lift_closed_typed G abort abort_type abort_typed) as H.
  change (Typed G (lift_closed abort)
    (Π (lift_closed GuardedTables.GuardedTables.boolean)
      (Π (can_at (var fzero))
        (Arrow (lift_closed Bottom) (holds_at (var (fsucc fzero))))))) in H.
  pose proof (tApp H Hb) as H1.
  unfold can_at, holds_at in H1; structural_substitution_in H1.
  unfold can_at in Hg; pose proof (tApp H1 Hg) as H2.
  structural_substitution_in H2.
  unfold abort_at, holds_at; eapply arrow_application; eassumption.
Qed.

Lemma abort_point_schema b :
  abort_at (lift_closed (GuardedTables.GuardedTables.point b))
    (lift_closed (GuardedTables.GuardedTables.canonical 2 b))
    (@var nat 1 fzero) =ᵝ
  (if b then lift_closed top_proof else var fzero).
Proof. destruct b; apply (RkCheck.check_conv_sound 256); vm_compute; reflexivity. Qed.

Theorem abort_point_beta {n} b (h : Term nat n) :
  abort_at (lift_closed (GuardedTables.GuardedTables.point b))
    (lift_closed (GuardedTables.GuardedTables.canonical 2 b)) h =ᵝ
  (if b then lift_closed top_proof else h).
Proof.
  pose proof (replace_equiv (fin_match h (fun i:Fin 0 => match i with end))
    _ _ (abort_point_schema b)) as H.
  unfold abort_at in *; destruct b; structural_substitution_in H; exact H.
Qed.

(** Composition threads low observations without introducing an Analysis
    endpoint.  Its full type has rank three, independent of path length. *)
Definition compose_arguments := [(0,B);(1,B);(2,B);
  (3,Observation (NVar 0) (NVar 1));
  (4,Observation (NVar 1) (NVar 2))].
Definition compose_type := close
  (npis compose_arguments (Observation (NVar 0) (NVar 2))) eq_refl.
Definition compose := close (nlams
  (compose_arguments ++ [(5,Holds (NVar 0))])
  (NApp (NVar 4) (NApp (NVar 3) (NVar 5)))) eq_refl.
Theorem compose_type_sorted : Typed ε compose_type (𝓤 3).
Proof. RkCheck.certify_with 256. Qed.
Theorem compose_typed : Typed ε compose compose_type.
Proof. RkCheck.certify_with 256. Qed.

(** A separately supplied low refuter of the source observation suffices
    for any canonical target.  This does not derive the refuter itself. *)
Definition failure_arguments := [(0,B);(1,B);(2,Can (NVar 1));
  (3,nArrow (Holds (NVar 0)) (NClosed Bottom))].
Definition failure_type := close
  (npis failure_arguments (Observation (NVar 0) (NVar 1))) eq_refl.
Definition failure := close (nlams
  (failure_arguments ++ [(4,Holds (NVar 0))])
  (napps (NClosed abort) [NVar 1; NVar 2; NApp (NVar 3) (NVar 4)])) eq_refl.
Theorem failure_type_sorted : Typed ε failure_type (𝓤 4).
Proof. RkCheck.certify_with 256. Qed.
Theorem failure_typed : Typed ε failure failure_type.
Proof. RkCheck.certify_with 512. Qed.

End LowValidityObservations.
Print Assumptions LowValidityObservations.abort_application.
Print Assumptions LowValidityObservations.abort_point_beta.
Print Assumptions LowValidityObservations.compose_typed.
Print Assumptions LowValidityObservations.failure_typed.
